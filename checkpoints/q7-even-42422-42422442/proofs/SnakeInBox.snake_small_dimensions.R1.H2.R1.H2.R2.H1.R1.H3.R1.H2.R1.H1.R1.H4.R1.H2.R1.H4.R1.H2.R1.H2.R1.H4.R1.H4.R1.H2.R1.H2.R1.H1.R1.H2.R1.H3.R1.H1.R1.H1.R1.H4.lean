import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1024123) (lf 1044953870201716748) (lf 57349)) (node (lf 86440483642843358226989070) (lf 954846689523949592) (lf 9076897092324469669996) (lf 86440483642843358226989070)) (node (lf 1007677) (lf 138552693194836) (lf 1007677) (lf 1007677)) (node (lf 53332287348761) (lf 1135024762163740744) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 11208417415) (lf 3424537) (lf 7969876226739257507860) (lf 11208417415)) (node (lf 31339370061861) (lf 1135014320024813612) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115624304824) (lf 6420178592157042720796) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832738461) (lf 127553751908372) (lf 14832738461) (lf 14832738461))) (node (node (lf 12013707411) (lf 3375425) (lf 936857579513495584) (lf 12013707411)) (node (lf 11745452175) (lf 85772107743256) (lf 11745452175) (lf 11745452175)) (node (lf 59928551661581) (lf 9297978755151535980574) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241477) (lf 1062950677531951160) (lf 15638241477) (lf 15638241477))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 1044936280431329328) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 116559775957036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 8855247898978539700270) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175161519) (lf 1044931879700398088) (lf 16175161519) (lf 16175161519)))) (node (node (node (lf 1335431) (lf 1024065) (lf 1107963581577822222) (lf 1335431)) (node (lf 35736342732825) (lf 85766739353628) (lf 35736342732825) (lf 35736342732825)) (node (lf 855787295240175770) (lf 711652308840333336) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 119311441764505) (lf 85221278220296) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 10201669766) (lf 3178789) (lf 891795194289324054) (lf 10201669766)) (node (lf 26941055082509) (lf 1008905279020490804) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 7895981168451274506268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338081) (lf 91269867290656) (lf 6510338081) (lf 6510338081))) (node (node (lf 86321931657363) (lf 3424585) (lf 1108015258624950304) (lf 86321931657363)) (node (lf 11216124835161333678120) (lf 86871887822876) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8707854109071898132676) (lf 864785690750451752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257831) (lf 972891879123910736) (lf 15638257831) (lf 15638257831))) (node (node (lf 48930482233365) (lf 10940039198) (lf 9076689898154307928120) (lf 48930482233365)) (node (lf 101717107957911) (lf 100067638165556) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 9298077843139431333934) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856689) (lf 1044949471886704648) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 9002893891570336563214) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 810737553727979550) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058205) (lf 6715398552731947221016) (lf 12685058205) (lf 12685058205)) (node (lf 679963) (lf 792718755963994124) (lf 679963) (lf 679963))) (node (node (lf 9887652997285959254020) (lf 3457325) (lf 9076770944255903072278) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 1080971125838446656) (lf 97318390243469) (lf 97318390243469)) (node (lf 98530627489893313900199942) (lf 7896071240443822080028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843877) (lf 747687708499165220) (lf 843877) (lf 843877))) (node (node (lf 7822230218758660702340) (lf 3490133) (lf 7305793448880598712356) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412365) (lf 138546787188776) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726059) (lf 639585916024897544) (lf 15906726059) (lf 15906726059))) (node (node (lf 119307280490633) (lf 12885450816) (lf 9002947964452679057476) (lf 119307280490633)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 1135006070466002996) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 8707529812508821061644) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1543577607) (lf 3260685) (lf 127553281196052) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 117658683621416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292335) (lf 7822284261949826400280) (lf 12819292335) (lf 12819292335)) (node (lf 8389402717) (lf 792718756098211854) (lf 8389402717) (lf 8389402717))) (node (node (lf 43433863536651) (lf 3522869) (lf 1107982273275625504) (lf 43433863536651)) (node (lf 25841409253391) (lf 117653516173347) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166948361) (lf 864777994169024542) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892515) (lf 1062940781927301158) (lf 1892515) (lf 1892515))) (node (node (lf 87421443301523) (lf 3375457) (lf 6789194543922755797030) (lf 87421443301523)) (node (lf 93091568025198314593222676) (lf 12885426216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131956429430988) (lf 9297969755648862617644) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091621) (lf 882780298318970888) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 18143888187405) (lf 15033983072) (lf 1108013064970485830) (lf 18143888187405)) (node (lf 3825639449) (lf 16107044936) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 963875879145553984) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 9002749775282748817420) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 548869) (lf 114852565098911132447113276) (lf 9076861010750892507148) (lf 548869)) (node (lf 86441664369572064459407374) (lf 1134990677303123992) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 417835) (lf 131956428636256) (lf 417835) (lf 417835)) (node (lf 53332287332425) (lf 8855392030659290234956) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1122313) (lf 3440925) (lf 8707754996888236507156) (lf 1122313)) (node (lf 10920724719606218129416) (lf 107214061289518) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 565315) (lf 7822131141761518780444) (lf 565315) (lf 565315)) (node (lf 6510338127) (lf 85222217744406) (lf 6510338127) (lf 6510338127))) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 1098987168514752544) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 95667712540696) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724082885) (lf 7896071241543333707806) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676901) (lf 936856482887630916) (lf 15906676901) (lf 15906676901))) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 1044953872617635888) (lf 7896026205551422750854)) (node (lf 31339772796967) (lf 138550008840236) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 7822239238048180518958) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1892527) (lf 7674674271766769500168) (lf 1892527) (lf 1892527)))) (node (node (node (lf 1597579) (lf 925793) (lf 1044925283033186318) (lf 1597579)) (node (lf 10625612834976808796184) (lf 85767142006812) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362575901) (lf 774702701744554008) (lf 4362575901) (lf 4362575901)) (node (lf 1008925627905638552) (lf 828747552714588168) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 9597722763) (lf 3309861) (lf 1062931982679539734) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 100060793167926) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 8855220867485170778140) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 107756703186971) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 86321931657349) (lf 3440973) (lf 7969741127546529169444) (lf 86321931657349)) (node (lf 132504104607919) (lf 98966515908636) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854107422429315212) (lf 864790088797028392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781959) (lf 127557845606488) (lf 16577781959) (lf 16577781959))) (node (node (lf 48930482233353) (lf 1597480) (lf 1062977067757174840) (lf 48930482233353)) (node (lf 101717107859607) (lf 12080234548) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 7527136372163099492404) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 8707836055084459556872) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1044953870335934478) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 918841536971112478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091037) (lf 8855220865286147522584) (lf 16980091037) (lf 16980091037)) (node (lf 1810635) (lf 891797947766325260) (lf 1810635) (lf 1810635))) (node (node (lf 112710479093899) (lf 3440943) (lf 792723697592205344) (lf 112710479093899)) (node (lf 130304812884133) (lf 5235081283) (lf 130304812884133) (lf 130304812884133)) (node (lf 117661100425350) (lf 954848888547246108) (lf 117661100425350) (lf 117661100425350)) (node (lf 876647) (lf 882795697320525860) (lf 876647) (lf 876647))) (node (node (lf 17044108140563) (lf 3424599) (lf 7969885242734605287460) (lf 17044108140563)) (node (lf 8929043885775664726162) (lf 105563719991326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192783) (lf 1080980466318344232) (lf 62128917192783) (lf 62128917192783)) (node (lf 59930564993069) (lf 5534689829625983565832) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 972861642219094152) (lf 13690830883) (lf 1062977068562481220) (lf 972861642219094152)) (node (lf 3825655861) (lf 112163071557696) (lf 3825655861) (lf 3825655861)) (node (lf 103367511405016791359471638) (lf 864791188845625398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664461493) (lf 747674506507845644) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 7305649324896429572116) (lf 2617368583)) (node (lf 100617059360903) (lf 138546787147816) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564847) (lf 9298023787849274884120) (lf 1564847) (lf 1564847)) (node (lf 6241820701) (lf 891797947900542990) (lf 6241820701) (lf 6241820701))) (node (node (lf 9961593105863866925062) (lf 3473719) (lf 972878680487821344) (lf 9961593105863866925062)) (node (lf 11142049619144025096206) (lf 138546787237955) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12101460473106039095304) (lf 7527046288075924013086) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1990851) (lf 891809493645049904) (lf 1990851) (lf 1990851))) (node (node (lf 118208171548823) (lf 3514795) (lf 9002803832771928522790) (lf 118208171548823)) (node (lf 99517816152213) (lf 14227767336) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 918828887084433452) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091565) (lf 1062924286098145288) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 85837127663781805736280076) (lf 16912769148) (lf 1062977069367787600) (lf 85837127663781805736280076)) (node (lf 94298575369917379513745432) (lf 117661435084876) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8191327264458147414166) (lf 8855392024062220468288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 6789194529629104635916) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104597278908) (lf 9002686725987477143566) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 774708756574732316) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548459) (lf 6346382606463792283672) (lf 1548459) (lf 1548459)) (node (lf 48933972287513) (lf 1135039055815114830) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 9740205152082650513412) (lf 3359007) (lf 1062977065341255700) (lf 9740205152082650513412)) (node (lf 11611234443) (lf 1135002771931029550) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 810733698323644444) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 792718756635082774) (lf 6375989279) (lf 6375989279))) (node (node (lf 29139004497941) (lf 3342661) (lf 1062963868517138464) (lf 29139004497941)) (node (lf 62125695688745) (lf 10201137176) (lf 62125695688745) (lf 62125695688745)) (node (lf 130305886871693) (lf 1134993975838048286) (lf 130305886871693) (lf 130305886871693)) (node (lf 9003074085041038983332) (lf 1062957274601717828) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 31337759301653) (lf 3539325) (lf 9076861030542101807152) (lf 31337759301653)) (node (lf 65424767508503) (lf 11677532206) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400518164) (lf 7896071250339426730030) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194609) (lf 9076626821371245559816) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1089541) (lf 3162371) (lf 9002803819577788989454) (lf 1089541)) (node (lf 303139) (lf 1080949679992627228) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 918817891967893528) (lf 4094009373) (lf 4094009373)) (node (lf 778333) (lf 972862740790706184) (lf 778333) (lf 778333))) (node (node (lf 13624270987) (lf 3227943) (lf 7305703369191469744150) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 1135007169977540662) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1026937276495052932) (lf 810733700068573212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123710025179345) (lf 108862053597216) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 117110136316053) (lf 3408207) (lf 7674638258362913259556) (lf 117110136316053)) (node (lf 1080969475564880044) (lf 112160655638556) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12322848423588720623686) (lf 1080963973643681832) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 131957033582820) (lf 1099008061853302892) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 84628054252200188107194376) (lf 11678277678) (lf 7969885260326791331908) (lf 84628054252200188107194376)) (node (lf 135802505322663) (lf 131953475846196) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 9298023803242437673012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 9076861008551869251592) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 9003074035555431710734) (lf 11074117765)) (node (lf 125906229436549) (lf 1008893184392585246) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 810731500642664472) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 1098963530625744908) (lf 1826971) (lf 1826971))) (node (node (lf 774704907278172292) (lf 3211569) (lf 1107975676205760544) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 112155421147203) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453701) (lf 7822338307344378200092) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 1062939682415673380) (lf 1892581) (lf 1892581))) (node (node (lf 30238650327059) (lf 3178841) (lf 8707800041680603316260) (lf 30238650327059)) (node (lf 33538930286629) (lf 116558836432926) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396716465226540220488) (lf 6715398563727063498796) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 68726792233005) (lf 1044916486537379848) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 237595) (lf 639043) (lf 1044949476047454278) (lf 237595)) (node (lf 31339772715033) (lf 123158187999296) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441748119) (lf 8855301946572114755638) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 936825693675978764) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4765048839) (lf 3195157) (lf 7305658332095684329492) (lf 4765048839)) (node (lf 1035927981061849222) (lf 864785690951942188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362543153) (lf 1134990677303164952) (lf 4362543153) (lf 4362543153)) (node (lf 15101305045) (lf 698140415546802196) (lf 15101305045) (lf 15101305045))) (node (node (lf 86871016292486) (lf 3309881) (lf 1107986671322202144) (lf 86871016292486)) (node (lf 11879702699) (lf 1135023662652096579) (lf 11879702699) (lf 11879702699)) (node (lf 13758980235) (lf 7084360459103108497438) (lf 13758980235) (lf 13758980235)) (node (lf 7852630117) (lf 1062946279485440048) (lf 7852630117) (lf 7852630117))) (node (node (lf 100615985488019) (lf 3244397) (lf 1044943976341749798) (lf 100615985488019)) (node (lf 103916265447573) (lf 16912449576) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 7896161321232462676012) (lf 14430134419) (lf 14430134419)) (node (lf 139104127393965) (lf 7969732104954111623176) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 846763051944411276) (lf 107212584583192) (lf 9076897076931306881104) (lf 846763051944411276)) (node (lf 106115288703129) (lf 14227767374) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 8855446067257749012544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913369) (lf 8707691942095406694412) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1335429) (lf 2023615) (lf 936826793187606542) (lf 1335429)) (node (lf 53328528793629) (lf 810733699330375708) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564827) (lf 8855139800492854706200) (lf 1564827) (lf 1564827)) (node (lf 6510288921) (lf 698134917183275016) (lf 6510288921) (lf 6510288921))) (node (node (lf 83572078723204) (lf 3490079) (lf 9076861015148939018260) (lf 83572078723204)) (node (lf 1417261) (lf 98961281540148) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 1008892084880736284) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 972862741730230294) (lf 1827031) (lf 1827031))) (node (node (lf 83417800140907063963435012) (lf 3260743) (lf 1108004263508508704) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 117657945423896) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510062301325) (lf 1080950779504345118) (lf 121510062301325) (lf 121510062301325)) (node (lf 6912794663) (lf 127556637384774) (lf 6912794663) (lf 6912794663))) (node (node (lf 31337759301641) (lf 13087473688) (lf 7674737348549831868472) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 117659421818926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 1080959575597318190) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175145169) (lf 9002893888271801679880) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 4630585349) (lf 3227907) (lf 7305793436785970806798) (lf 4630585349)) (node (lf 1400995) (lf 89620801191966) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 7527046284777389129752) (lf 12953559213) (lf 12953559213)) (node (lf 778315) (lf 698136016963354636) (lf 778315) (lf 778315))) (node (node (lf 42333143932939) (lf 3457321) (lf 1044943975268007958) (lf 42333143932939)) (node (lf 130304007577771) (lf 954868679756505152) (lf 130304007577771) (lf 130304007577771)) (node (lf 56630687899719) (lf 864776895194464284) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709958095064) (lf 129752774836256) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 117110136283269) (lf 3375445) (lf 7674674287159932289060) (lf 117110136283269)) (node (lf 3691421747) (lf 123155772080156) (lf 3691421747) (lf 3691421747)) (node (lf 12322848423588720590862) (lf 1135012667535654952) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16108036324) (lf 5239505895649074839560) (lf 16108036324) (lf 16108036324))) (node (node (lf 101715094462601) (lf 12215148598) (lf 9076689904751377694788) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1135006070465953844) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 666609712812425228) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 8707538824106122330132) (lf 13221798021)) (node (lf 1026919682161262724) (lf 107213926793256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575607) (lf 8264961083723387158552) (lf 12953575607) (lf 12953575607)) (node (lf 999920077649821850) (lf 738675560569667598) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7527046286980775231620) (lf 3391797) (lf 882802288551657504) (lf 7527046286980775231620)) (node (lf 1433647) (lf 1080976073842098252) (lf 1433647) (lf 1433647)) (node (lf 44535120453641) (lf 8855401011470265925660) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876131) (lf 882796796832153638) (lf 1876131) (lf 1876131))) (node (node (lf 84022336846697872777953286) (lf 3473755) (lf 1062977066414997540) (lf 84022336846697872777953286)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430988) (lf 810742496161595436) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091627) (lf 1044917586049024008) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1302683) (lf 14362001443) (lf 8707836089169320017990) (lf 1302683)) (node (lf 35737953542169) (lf 639048) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441649815) (lf 7896125303430559924288) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041811574325428) (lf 1107962482066194444) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13355786375) (lf 3211543) (lf 1044936278552281108) (lf 13355786375)) (node (lf 22542605918217) (lf 94563235029036) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691389105) (lf 7896161310237346398232) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 882790749048438804) (lf 14832804045) (lf 14832804045))) (node (node (lf 783713206178758790) (lf 3473723) (lf 127556502716448) (lf 783713206178758790)) (node (lf 12819243183) (lf 1135030259721961539) (lf 12819243183) (lf 12819243183)) (node (lf 42336231399437) (lf 7084369466302363254814) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852564517) (lf 891813891691561016) (lf 7852564517) (lf 7852564517))) (node (node (lf 118208171532423) (lf 3252619) (lf 1062977066549215270) (lf 118208171532423)) (node (lf 134702322458773) (lf 105564659515436) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 7084360467899201519662) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298240007368015970476) (lf 1044926382142177288) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 8117414155484147122316) (lf 89620398800920) (lf 9076861052532334362712) (lf 8117414155484147122316)) (node (lf 105565532881048) (lf 16912449614) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973401685) (lf 138546787237960) (lf 5973401685) (lf 5973401685)) (node (lf 958553) (lf 7969885229540465754124) (lf 958553) (lf 958553)))))) (node (node (node (node (node (lf 90117) (lf 1007731) (lf 1062977064804384780) (lf 90117)) (node (lf 86441664234464075638292494) (lf 963853888912908312) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516147) (lf 123159664394326) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 1080987063388209224) (lf 5973401673) (lf 5973401673))) (node (node (lf 13355901063) (lf 3522841) (lf 1044942875622146068) (lf 13355901063)) (node (lf 26940786647049) (lf 819750794189783086) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115624304816) (lf 7084261378811794538524) (lf 106115624304816) (lf 106115624304816)) (node (lf 16980353181) (lf 1062934734143586324) (lf 16980353181) (lf 16980353181))) (node (node (lf 14161191059) (lf 3408193) (lf 972886377069330464) (lf 14161191059)) (node (lf 11745419407) (lf 86871619387416) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947140) (lf 864777994706092062) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241445) (lf 891820488761327684) (lf 15638241445) (lf 15638241445))) (node (node (lf 7896026205551489900690) (lf 3219847) (lf 8707691961886615994416) (lf 7896026205551489900690)) (node (lf 9002857884217955877012) (lf 117659287601196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 9297969756748374245422) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974503) (lf 9002803816279254106120) (lf 1974503) (lf 1974503)))) (node (node (node (lf 1597575) (lf 8389533793) (lf 6125057700878335901710) (lf 1597575)) (node (lf 53328528777241) (lf 107212853280796) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548349) (lf 711652309242986520) (lf 1548349) (lf 1548349)) (node (lf 123709622509721) (lf 738675560167014408) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 10201669764) (lf 3195173) (lf 936831191234117654) (lf 10201669764)) (node (lf 59926672416805) (lf 1080962877555081268) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 6715398554930970476572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321753) (lf 96767425511456) (lf 6510321753) (lf 6510321753))) (node (node (lf 99516071190675) (lf 3457353) (lf 1108019656671526944) (lf 99516071190675)) (node (lf 11216124835161333661736) (lf 10469310492) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8117504253868195217548) (lf 94562832187432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023655) (lf 127557308735568) (lf 2023655) (lf 2023655))) (node (node (lf 31337759285257) (lf 10603749406) (lf 1044949475107930168) (lf 31337759285257)) (node (lf 135802102669491) (lf 105565196386356) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307415701) (lf 8855392014166615818286) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057660081) (lf 8707800026287440527368) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 7969885230639977381902) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 864777994370547742) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980091061) (lf 7084333434206809341976) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608356753915930) (lf 792710508485935116) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9887797112474035109892) (lf 3506477) (lf 1062977065475473430) (lf 9887797112474035109892)) (node (lf 130304007577765) (lf 1135012667535679552) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217785703672605851654) (lf 8855301932278463594524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876645) (lf 747687706351681572) (lf 876645) (lf 876645))) (node (node (lf 7822230220957683957892) (lf 3539285) (lf 7674728330355460833316) (lf 7822230220957683957892)) (node (lf 16308936883) (lf 95668115193886) (lf 16308936883) (lf 16308936883)) (node (lf 62127843434573) (lf 1080976068271767592) (lf 62127843434573) (lf 62127843434573)) (node (lf 1925323) (lf 7969633025762309292040) (lf 1925323) (lf 1925323))) (node (node (lf 119309428007061) (lf 13087801408) (lf 1044953873959813188) (lf 119309428007061)) (node (lf 35737953558581) (lf 131953610063926) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151174) (lf 8265096207105371308084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576213) (lf 9076464693983683182604) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 1062930883167911956) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 123156241842216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 7896071238244798824472) (lf 12819292319) (lf 12819292319)) (node (lf 6510321693) (lf 828747553117241358) (lf 6510321693) (lf 6510321693))) (node (node (lf 43433863667727) (lf 3359031) (lf 882806686598234144) (lf 43433863667727)) (node (lf 34637770711055) (lf 117653516173379) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933703852041) (lf 86866250760222) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990891) (lf 828759098861748272) (lf 1990891) (lf 1990891))) (node (node (lf 118207768879251) (lf 3408225) (lf 7305703377987562766374) (lf 118207768879251)) (node (lf 101716973740197) (lf 589864) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 7084369473998944649260) (lf 1728595) (lf 1728595)) (node (lf 132507057823949) (lf 891787497707929608) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 85835946946058649289785356) (lf 16107462768) (lf 9076861042636729712710) (lf 85835946946058649289785356)) (node (lf 4362543145) (lf 16912449608) (lf 4362543145) (lf 4362543145)) (node (lf 135804653068487) (lf 1080969471202017344) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 6789149493632830849036) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 90119) (lf 139104664527037) (lf 9002677718788222386190) (lf 90119)) (node (lf 105014031999119) (lf 711654507528044572) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558540946620442) (lf 138553498501216) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288981) (lf 8855401037858544992332) (lf 6510288981) (lf 6510288981))) (node (node (lf 40134926082057) (lf 3473693) (lf 8707800032884510294036) (lf 40134926082057)) (node (lf 1400875) (lf 954858784151855150) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 8855148809891132719132) (lf 581699) (lf 581699)) (node (lf 6510338079) (lf 82471626735638) (lf 6510338079) (lf 6510338079))) (node (node (lf 1220629) (lf 3227973) (lf 1107994367903711264) (lf 1220629)) (node (lf 35737416622125) (lf 98966247473176) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323595) (lf 8855301933377975222302) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443547845) (lf 972885279906660420) (lf 16443547845) (lf 16443547845))) (node (node (lf 1253401) (lf 3441021) (lf 9002983982254581809200) (lf 1253401)) (node (lf 34638441930791) (lf 98967723868206) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 7527136368864564609070) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131957100691630) (lf 1044936277746974728) (lf 131957100691630) (lf 131957100691630)))) (node (node (node (lf 1335443) (lf 925761) (lf 6789149494732342476814) (lf 1335443)) (node (lf 10625756950164884652056) (lf 954848888547205148) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4094074925) (lf 810731499300388888) (lf 4094074925) (lf 4094074925)) (node (lf 119311374647448) (lf 882790748243132424) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 11476770955) (lf 3326245) (lf 1107967979624333334) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 954863182198366262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026937276964839618) (lf 9297942725255005323292) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6510288929) (lf 107762541953056) (lf 6510288929) (lf 6510288929))) (node (node (lf 99516339658901) (lf 3457357) (lf 1044926384021225508) (lf 99516339658901)) (node (lf 132504104607917) (lf 100066027552796) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898083468) (lf 954862082686615592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781927) (lf 1062968269717995608) (lf 16577781927) (lf 16577781927))) (node (node (lf 48932092846089) (lf 11544059948) (lf 1099005864776204344) (lf 48932092846089)) (node (lf 135802102669479) (lf 116560312827956) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 864790089736650804) (lf 134704470204565) (lf 134704470204565)) (node (lf 111830139851395719213236274) (lf 1062977064535949320) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 9002983963562884136974) (lf 11074084997)) (node (lf 99517413499013) (lf 86866653634590) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 9297942723055982067736) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 936833944040112140) (lf 1810587) (lf 1810587))) (node (node (lf 95118293049477) (lf 3457327) (lf 828752495148040224) (lf 95118293049477)) (node (lf 130303739076749) (lf 116553870278723) (lf 130303739076749) (lf 130303739076749)) (node (lf 126457193447558) (lf 963856087936204828) (lf 126457193447558) (lf 126457193447558)) (node (lf 843843) (lf 891802896575283236) (lf 843843) (lf 843843))) (node (node (lf 30238650343447) (lf 3473751) (lf 1044943976207532068) (lf 30238650343447)) (node (lf 1482805) (lf 10603790366) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 1135023662652096552) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727060930637) (lf 666607513789169672) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 972878684850667668) (lf 13691543628) (lf 1099005865581510724) (lf 972878684850667668)) (node (lf 35737953558569) (lf 12885540928) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215052822) (lf 7527136373262611120182) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664330421) (lf 792710503452639244) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4764852231) (lf 3293455) (lf 7674584206371291693076) (lf 4764852231)) (node (lf 819750800901554310) (lf 783720904101576748) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1564831) (lf 954846689523990552) (lf 1564831) (lf 1564831)) (node (lf 8389369933) (lf 936833944174329870) (lf 8389369933) (lf 8389369933))) (node (node (lf 96217938911371) (lf 3506487) (lf 127555697311776) (lf 96217938911371)) (node (lf 11142112670088899674126) (lf 963886874261880899) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1663051) (lf 6641611579735509680158) (lf 1663051) (lf 1663051)) (node (lf 1990819) (lf 936845489918836784) (lf 1990819) (lf 1990819))) (node (node (lf 100615582834823) (lf 3162467) (lf 1044936279760240678) (lf 100615582834823)) (node (lf 134702322573477) (lf 14362001448) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 1135001672419442732) (lf 16309199059) (lf 16309199059)) (node (lf 132507057627309) (lf 1107960283042938888) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 85837127663780156267462668) (lf 16912449603) (lf 1099005866386817104) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 123158993305676) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 9298113881832055013440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805189939383) (lf 1044931879968833548) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1106053) (lf 139104060407996) (lf 747675606019473422) (lf 1106053)) (node (lf 999903581552459918) (lf 878296495806578716) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548443) (lf 7084252369413516525592) (lf 1548443) (lf 1548443)) (node (lf 5973385241) (lf 9298167936022699835476) (lf 5973385241) (lf 5973385241))) (node (node (lf 79791760605869319544422404) (lf 3408159) (lf 1099005862360285204) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 1135014320159031342) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 819740897712603164) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 828747553654112278) (lf 15101321431) (lf 15101321431))) (node (node (lf 46731190542357) (lf 3162439) (lf 1098992666072973344) (lf 46731190542357)) (node (lf 62126769446959) (lf 112160387203096) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510062301381) (lf 8855355976573503766558) (lf 121510062301381) (lf 121510062301381)) (node (lf 1892455) (lf 1098986071620747332) (lf 1892455) (lf 1892455))) (node (node (lf 48929945346069) (lf 3383707) (lf 7305793459875714990136) (lf 48929945346069)) (node (lf 65424633159703) (lf 112161863598126) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 8855301942174068244526) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175177961) (lf 7969876220142187741192) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7305739393590442262542) (lf 872488965)) (node (lf 319523) (lf 1080971123422527516) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 6420241640352802766872) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 127553751810056) (lf 761939) (lf 761939))) (node (node (lf 7453250302387237781643) (lf 3260711) (lf 7674674279463350894614) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 918839882200670272) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172895966150788) (lf 7084369465202851627036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890961617) (lf 114359611818016) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 99516339626117) (lf 3440975) (lf 7969786163542802956324) (lf 99516339626117)) (node (lf 131954281685166) (lf 10469621788) (lf 131954281685166) (lf 131954281685166)) (node (lf 100948774286038799349235726) (lf 1135007169977434152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957033582820) (lf 1108015258624950299) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 84122774184073) (lf 13087653934) (lf 1044943978355015748) (lf 84122774184073)) (node (lf 135801968320663) (lf 138550545711156) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 918833285130944564) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880275) (lf 639588115048153100) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 9076861011850404134926) (lf 13221601413)) (node (lf 810742502000967812) (lf 1080950779504255006) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309039) (lf 7084369463003828371480) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 1098955283147685900) (lf 1728715) (lf 1728715))) (node (node (lf 918820095354028164) (lf 3244337) (lf 891803990382395424) (lf 918820095354028164)) (node (lf 8707709976289488486540) (lf 954875276826345539) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166964805) (lf 8855355975473992138780) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 1098968479434702884) (lf 1925349) (lf 1925349))) (node (node (lf 47830836371475) (lf 3359067) (lf 9002947946860493013028) (lf 47830836371475)) (node (lf 31339638464533) (lf 117658348077086) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078771784) (lf 783720898397323308) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 110016824881924623630630988) (lf 8707529810309797806088) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 253979) (lf 1597518) (lf 8707800060372300988486) (lf 253979)) (node (lf 3825655849) (lf 131954281152576) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881991) (lf 1080963973643878454) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513849524) (lf 127552744325132) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 1044926382947483668) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 918828892922937388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543137) (lf 918817892102406168) (lf 4362543137) (lf 4362543137)) (node (lf 15101305037) (lf 85222083526676) (lf 15101305037) (lf 15101305037))) (node (node (lf 95667109314694) (lf 3359035) (lf 891820483057057824) (lf 95667109314694)) (node (lf 105015240155303) (lf 1080981565829988419) (lf 105015240155303) (lf 105015240155303)) (node (lf 1053954476615417994) (lf 810734799580200990) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315693637) (lf 1098975076504469552) (lf 7315693637) (lf 7315693637))) (node (node (lf 118208171532435) (lf 3285391) (lf 8707800042780114944038) (lf 118208171532435)) (node (lf 101716973625493) (lf 95669054717996) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 8855392013067104190508) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167116) (lf 1044925282630533128) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 990878240020267148) (lf 783709902542848024) (lf 1062977069904658520) (lf 990878240020267148)) (node (lf 864792845495992472) (lf 14362001486) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777753) (lf 9298167925027583557696) (lf 1777753) (lf 1777753)) (node (lf 974937) (lf 7305793435686459179020) (lf 974937) (lf 974937))))) (node (node (node (node (lf 1597573) (lf 16510599358) (lf 972855590743441422) (lf 1597573)) (node (lf 35736342749209) (lf 864776894858919964) (lf 35736342749209) (lf 35736342749209)) (node (lf 1466539) (lf 6420178589958019465240) (lf 1466539) (lf 1466539)) (node (lf 5973286937) (lf 698136016694919176) (lf 5973286937) (lf 5973286937))) (node (node (lf 83572078723204) (lf 3522847) (lf 792716001010778134) (lf 83572078723204)) (node (lf 26941055131685) (lf 954862082686738484) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734412161093) (lf 6641602571436743295004) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 127553751924758) (lf 14967038111) (lf 14967038111))) (node (node (lf 83418980732527781374738436) (lf 3293511) (lf 129757942218784) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 123155503644696) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306155323533) (lf 8855392005370522796062) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908967) (lf 1062958374113345606) (lf 1908967) (lf 1908967))) (node (node (lf 48929945346057) (lf 10940022812) (lf 7969885253729721565240) (lf 48929945346057)) (node (lf 93696104703966975552176150) (lf 123156980039726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 1135002771931070510) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175145137) (lf 1044943974328483848) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1409392645) (lf 3260675) (lf 7969876223440722624526) (lf 1409392645)) (node (lf 1466531) (lf 107212987236382) (lf 1466531) (lf 1466531)) (node (lf 12953559197) (lf 7895981166252251250712) (lf 12953559197) (lf 12953559197)) (node (lf 1007711) (lf 698139315498287116) (lf 1007711) (lf 1007711))) (node (node (lf 42334217674763) (lf 3375405) (lf 8707800033984021921814) (lf 42334217674763)) (node (lf 130303739125925) (lf 963875879145463872) (lf 130303739125925) (lf 130303739125925)) (node (lf 47833655336967) (lf 7527136358968959959068) (lf 47833655336967) (lf 47833655336967)) (node (lf 123709958095056) (lf 135247849324571) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 1044936279626022948) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 131951865233436) (lf 3557187603) (lf 3557187603)) (node (lf 12322848423038629232654) (lf 112155286896680) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1925227) (lf 5460866824533992112136) (lf 1925227) (lf 1925227))) (node (node (lf 119307280507017) (lf 12214362166) (lf 7969930296323065118788) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 12214452278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 7822338320538517733428) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566549) (lf 6124985642184786214924) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 7231862348606289805445) (lf 3178765) (lf 828743699054985236) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 98966985670696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 864774696171208728) (lf 12953575599) (lf 12953575599)) (node (lf 1810525) (lf 738668412469018638) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453707908) (lf 3424565) (lf 891809487940616224) (lf 918828892453707908)) (node (lf 26941189349415) (lf 1135019264605519939) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933166964745) (lf 9298239962830412316700) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 891803996086911014) (lf 1925351) (lf 1925351))) (node (node (lf 84023517438318590189256710) (lf 3490139) (lf 1099005863434027044) (lf 84023517438318590189256710)) (node (lf 93089501971846011145191444) (lf 11543085096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16107839692) (lf 7822230229749414133804) (lf 16107839692) (lf 16107839692)) (node (lf 132507057873069) (lf 8707538817509052563464) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269907) (lf 14362001475) (lf 9002983994349209714758) (lf 1269907)) (node (lf 4362543157) (lf 14227767368) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 8855355995265201438784) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 6789140486433576091660) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 3277079) (lf 8707691946493453205524) (lf 10134610055)) (node (lf 31339370061863) (lf 107213927071788) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115557171377) (lf 8855401009271242670104) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980353237) (lf 882786899080019988) (lf 16980353237) (lf 16980353237))) (node (node (lf 1543675923) (lf 3506491) (lf 1062957271447273504) (lf 1543675923)) (node (lf 11879702671) (lf 1135039058432458864) (lf 11879702671) (lf 11879702671)) (node (lf 59928820162629) (lf 7527091324072197799966) (lf 59928820162629) (lf 59928820162629)) (node (lf 6778560549) (lf 936849882931986459) (lf 6778560549) (lf 6778560549))) (node (node (lf 118209782210711) (lf 3424633) (lf 1099005863568244774) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 11543314476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 810743595270570030) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298226494919463764140) (lf 9002758780282980319240) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302559) (lf 107212584845336) (lf 1099008067020685420) (lf 1302559)) (node (lf 516157) (lf 117661971955796) (lf 516157) (lf 516157)) (node (lf 48934106603545) (lf 1080980466318344264) (lf 48934106603545) (lf 48934106603545)) (node (lf 958521) (lf 1044943974596919308) (lf 958521) (lf 958521)))))) (node (node (node (node (node (lf 155653) (lf 2072701) (lf 1099005861823414284) (lf 155653)) (node (lf 86441664369572614550798358) (lf 1080947480969371672) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516139) (lf 131955757547606) (lf 516139) (lf 516139)) (node (lf 48934106505241) (lf 1135030259721961544) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 13356032135) (lf 3375389) (lf 7969885233938512265236) (lf 13356032135)) (node (lf 31338833158153) (lf 864786790463569966) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115624272048) (lf 711654507863588892) (lf 106115624272048) (lf 106115624272048)) (node (lf 1826911) (lf 1098959680723705876) (lf 1826911) (lf 1826911))) (node (node (lf 12013723795) (lf 3547567) (lf 127556636950560) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 10200875032) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344237589254090412032012) (lf 7527136360068471586846) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443613413) (lf 936856480001851419) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026202252887867526) (lf 3375485) (lf 1044942877501194288) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 7084369475098456277038) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974447) (lf 7231952413996934955016) (lf 1974447) (lf 1974447)))) (node (node (node (lf 1204363) (lf 8389533761) (lf 6789140487533087719438) (lf 1204363)) (node (lf 53330676293661) (lf 918820090991370268) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575925) (lf 8855148807692109463576) (lf 4362575925) (lf 4362575925)) (node (lf 123709622493337) (lf 747682759421771784) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1138699) (lf 3227941) (lf 972859988789952534) (lf 1138699)) (node (lf 59926672416781) (lf 1080962874132160564) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115943859833552900) (lf 7084333436405832597532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510321745) (lf 101165472088096) (lf 6510321745) (lf 6510321745))) (node (node (lf 99516339626131) (lf 3375437) (lf 6789149506826970382372) (lf 99516339626131)) (node (lf 106114751783085) (lf 94568469331996) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 918828887084204072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1892551) (lf 1062963871671484496) (lf 1892551) (lf 1892551))) (node (node (lf 48929945329673) (lf 13087522846) (lf 9076734934150581715000) (lf 48929945329673)) (node (lf 105015777091751) (lf 12080185396) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 9298239972726016966702) (lf 134704738771093) (lf 134704738771093)) (node (lf 132506789224625) (lf 9002947931467330224136) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 1044943974731137038) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 86866250981406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 7822203197156533583896) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 828747552983023628) (lf 1827037) (lf 1827037))) (node (node (lf 9887797121270128132100) (lf 3522861) (lf 1108013061749260310) (lf 9887797121270128132100)) (node (lf 103915728511117) (lf 112155286896675) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 9298023790048298139676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827459) (lf 792723704772952100) (lf 827459) (lf 827459))) (node (node (lf 7822230220957885309060) (lf 3359063) (lf 1044942876695887908) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 98966650126366) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 1135019264605519912) (lf 53331750412361) (lf 53331750412361)) (node (lf 1925291) (lf 1044913188002447368) (lf 1925291) (lf 1925291))) (node (node (lf 119309428007049) (lf 589891) (lf 8707836088069808390212) (lf 119309428007049)) (node (lf 31339772813353) (lf 138550679928886) (lf 31339772813353) (lf 31339772813353)) (node (lf 103366625961301253300994070) (lf 9298167918430513791028) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 1044917586317459468) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4764803079) (lf 3162383) (lf 1098959680723746836) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 131954482479144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564855) (lf 8265006119719660945432) (lf 1564855) (lf 1564855)) (node (lf 6241820749) (lf 882790748645785614) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961448981879698046982) (lf 3408183) (lf 891813885987192864) (lf 9961448981879698046982)) (node (lf 91276186993368266130636814) (lf 123151745400899) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12101460473106039095364) (lf 1134993975837786142) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1925315) (lf 828759096714264624) (lf 1925315) (lf 1925315))) (node (node (lf 87421443301511) (lf 3440993) (lf 7969786164642314584102) (lf 87421443301511)) (node (lf 101716973740181) (lf 13690830888) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 7527136367765052981292) (lf 5839167571) (lf 5839167571)) (node (lf 132507057823917) (lf 936823494652723208) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 85837127537679366701088780) (lf 16107044931) (lf 1044953874765119568) (lf 85837127537679366701088780)) (node (lf 4362543129) (lf 13690847308) (lf 4362543129) (lf 4362543129)) (node (lf 135804116066455) (lf 1135012667535769664) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 7674593209172499939340) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 155655) (lf 139104597410012) (lf 675618011578810382) (lf 155655)) (node (lf 855771350710796430) (lf 89620666974236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564861) (lf 138554572243056) (lf 1564861) (lf 1564861)) (node (lf 53332287332377) (lf 9298239989218691383372) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 9740061028098481635332) (lf 3490077) (lf 1044953870738587668) (lf 9740061028098481635332)) (node (lf 3154485291) (lf 1080959575597277230) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 9297870667660967264284) (lf 614467) (lf 614467)) (node (lf 6376054863) (lf 738675561106538518) (lf 6376054863) (lf 6376054863))) (node (node (lf 15944596496403) (lf 3260741) (lf 972891874627551264) (lf 15944596496403)) (node (lf 62125695688749) (lf 100065759117336) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082829) (lf 9298023791147809767454) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547813) (lf 127556503429188) (lf 16443547813) (lf 16443547813))) (node (node (lf 18143619768341) (lf 3473789) (lf 1062977067220303920) (lf 18143619768341)) (node (lf 31339772698647) (lf 100067235512366) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974708232082422267924) (lf 864786791201767470) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 8707691939896383438856) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1597587) (lf 794689) (lf 1044926382544830478) (lf 1597587)) (node (lf 10625756967207516225560) (lf 963856087936163868) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4094074909) (lf 819738698689347608) (lf 4094074909) (lf 4094074909)) (node (lf 123159866687640) (lf 891797947497889800) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 13624254603) (lf 3162407) (lf 7674584207470803320854) (lf 13624254603)) (node (lf 90673421184014633310388236) (lf 1008906378532118582) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 954875284410613892) (lf 7084360458003596869660) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6510223393) (lf 107760394469408) (lf 6510223393) (lf 6510223393))) (node (node (lf 117108525703317) (lf 3490125) (lf 9002758795676143108132) (lf 117108525703317)) (node (lf 105564995961004) (lf 105563585773596) (lf 105564995961004) (lf 105564995961004)) (node (lf 44535523106831) (lf 1135006070465789992) (lf 44535523106831) (lf 44535523106831)) (node (lf 15503777959) (lf 129757942603884) (lf 15503777959) (lf 15503777959))) (node (node (lf 84628054252200188107210772) (lf 11543273516) (lf 9076861034940148318264) (lf 84628054252200188107210772)) (node (lf 135802102669463) (lf 117659824472116) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 7896071253637961613364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 1099005861554978824) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 1062977064938602510) (lf 13221568645)) (node (lf 125906229502117) (lf 954849988058832926) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 6715425574329711493144) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 127553751842828) (lf 1827027) (lf 1827027))) (node (node (lf 112710479093893) (lf 3506479) (lf 936838887815544864) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 117653516124227) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575395639430) (lf 1008892084880998428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843811) (lf 936838892849070116) (lf 843811) (lf 843811))) (node (node (lf 47830836387863) (lf 3490135) (lf 7969930278730879074340) (lf 47830836387863)) (node (lf 31339638579237) (lf 112160789856286) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 1135039055815114792) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930605) (lf 6789068426640514777096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 972878684850667656) (lf 13690830915) (lf 1108013064836268100) (lf 972878684850667656)) (node (lf 35737953558553) (lf 116561118134336) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441748167) (lf 864791189248278582) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705544077493) (lf 828739301008474124) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2617434119) (lf 3522835) (lf 1044925283435839508) (lf 2617434119)) (node (lf 1035927981531652258) (lf 878297596391964716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1581121) (lf 1008889885857742872) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 127553751859214) (lf 6241755165) (lf 6241755165))) (node (node (lf 96217938911367) (lf 3522871) (lf 1062950674377408544) (lf 96217938911367)) (node (lf 11142112670088899641358) (lf 1008922871206674499) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5302231115) (lf 7084333437505344225310) (lf 5302231115) (lf 5302231115)) (node (lf 8929278100447367282850) (lf 972874286937866288) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118207768879239) (lf 3309923) (lf 7305793449980110340134) (lf 118207768879239)) (node (lf 134702322573461) (lf 15033172008) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 7822338316140471222316) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590605) (lf 6789140484234552836104) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 103914386137229) (lf 16913031292) (lf 1108013065641574480) (lf 103914386137229)) (node (lf 101717107974297) (lf 131955086458956) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 8855401031261475225664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1112522164304265398) (lf 9002803818478277361676) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138821) (lf 1139544861982818492) (lf 882783596853854222) (lf 1138821)) (node (lf 18144022470681) (lf 878297595318222876) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564851) (lf 702645109585575960) (lf 1564851) (lf 1564851)) (node (lf 6510288969) (lf 9298239994716249522262) (lf 6510288969) (lf 6510288969))) (node (node (lf 9740205152083657170950) (lf 3440927) (lf 1108013061615042580) (lf 9740205152083657170950)) (node (lf 11745452171) (lf 864790088998453300) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 85767141785628) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 891797948437413910) (lf 1843423) (lf 1843423))) (node (node (lf 46732801155093) (lf 3211591) (lf 1107999865461932064) (lf 46732801155093)) (node (lf 35737416605737) (lf 10201186328) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323589) (lf 963857187447881758) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798663) (lf 936857584546742342) (lf 7986798663) (lf 7986798663))) (node (node (lf 18143619768329) (lf 10939990040) (lf 7674728341350577111096) (lf 18143619768329)) (node (lf 93694038668630720082395158) (lf 11677581358) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771155) (lf 9298023799943902789678) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175177937) (lf 1044942874816839688) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 1044936278149627918) (lf 1409359877)) (node (lf 1351843) (lf 1134996726765027356) (lf 1351843) (lf 1351843)) (node (lf 8389107741) (lf 6715389545532692463640) (lf 8389107741) (lf 8389107741)) (node (lf 1007709) (lf 1062934733338279944) (lf 1007709) (lf 1007709))) (node (node (lf 1155085) (lf 3309863) (lf 7969876227838769135638) (lf 1155085)) (node (lf 97318390292645) (lf 918841539252813888) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 819740898920677404) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764496) (lf 118757658394656) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117108525670533) (lf 3457359) (lf 1044931881579446308) (lf 117108525670533)) (node (lf 131954281685164) (lf 116558702215196) (lf 131954281685164) (lf 131954281685164)) (node (lf 12322785372643846045710) (lf 105557948629032) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 15638249700) (lf 1108015261108060268) (lf 15638249700) (lf 15638249700))) (node (node (lf 101715094462613) (lf 12080930868) (lf 8707755023276515573828) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 98961281581108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 1044913188270882828) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074183301) (lf 3260681) (lf 675621310113693716) (lf 11074183301)) (node (lf 1026919682631049378) (lf 1134993975838007326) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309023) (lf 819738699897421848) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 85221680873486) (lf 1728667) (lf 1728667))) (node (node (lf 918828891447050372) (lf 3309873) (lf 127554489204768) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 963882476215304259) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 40136939708425) (lf 1080949679992717340) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 792724804284579878) (lf 1990885) (lf 1990885))) (node (node (lf 47832446984211) (lf 3391835) (lf 9076734923155465437220) (lf 47832446984211)) (node (lf 64325255864357) (lf 123155906297886) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078755400) (lf 7084360466799689891884) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 110016824881924623630434348) (lf 675614713043927048) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 221203) (lf 14227767363) (lf 9002947965552190685254) (lf 221203)) (node (lf 3825655833) (lf 138551351017536) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881943) (lf 918839882334961728) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 1062926485121400844) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10134560903) (lf 3293461) (lf 9002803822876323872788) (lf 10134560903)) (node (lf 26940786663461) (lf 918841537910636588) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362477601) (lf 8855355973274968883224) (lf 4362477601) (lf 4362477601)) (node (lf 16980386013) (lf 738675560972320788) (lf 16980386013) (lf 16980386013))) (node (node (lf 95668115988618) (lf 3391803) (lf 936856480001851424) (lf 95668115988618)) (node (lf 97318524477583) (lf 1135024762163740739) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 8855247890182446678046) (lf 1679437) (lf 1679437)) (node (lf 7315693605) (lf 1107982275759226928) (lf 7315693605) (lf 7315693605))) (node (node (lf 118209782145171) (lf 3482023) (lf 1044953871946547238) (lf 118209782145171)) (node (lf 134702591025317) (lf 98967589650476) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 8855401020266358947884) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 9002749773083725561864) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 990895282651873428) (lf 810737553325326360) (lf 1099005866923688024) (lf 990895282651873428)) (node (lf 101717040857240) (lf 15033172046) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348821) (lf 9298239982621621616704) (lf 53332287348821) (lf 53332287348821)) (node (lf 974905) (lf 7969876222341210996748) (lf 974905) (lf 974905))))) (node (node (node (node (lf 1138823) (lf 1024113) (lf 127552878542862) (lf 1138823)) (node (lf 53328528793625) (lf 878307490923020316) (lf 53328528793625) (lf 53328528793625)) (node (lf 1466523) (lf 6715326495137909162008) (lf 1466523) (lf 1466523)) (node (lf 103971162662587912732344344) (lf 698139315229851656) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 9195012228) (lf 3244321) (lf 828744798566613014) (lf 9195012228)) (node (lf 24741897609229) (lf 963869282075697204) (lf 24741897609229) (lf 24741897609229)) (node (lf 55531042086981) (lf 7527046286976412385308) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826975) (lf 1062934734277804054) (lf 1826975) (lf 1826975))) (node (node (lf 83418980840614172431630340) (lf 3342663) (lf 134155988795424) (lf 83418980840614172431630340)) (node (lf 11216124826914795126824) (lf 131951596797976) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121509793800333) (lf 8855401012569777553438) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 1098987171132375110) (lf 16577798375) (lf 16577798375))) (node (node (lf 18143619751945) (lf 10469531676) (lf 1044943977549709368) (lf 18143619751945)) (node (lf 93696104730989123407757334) (lf 131953073193006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007239381) (lf 7822338317239982850094) (lf 134705007239381) (lf 134705007239381)) (node (lf 16174948529) (lf 8707754990291166740488) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 1044942875219492878) (lf 2483134469)) (node (lf 1351717) (lf 774708756708950046) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 8855211858086892765208) (lf 16980123837) (lf 16980123837)) (node (lf 680011) (lf 738675560435449868) (lf 680011) (lf 680011))) (node (node (lf 24740957888517) (lf 3391789) (lf 1044953870872805398) (lf 24740957888517)) (node (lf 130303739125901) (lf 1008911876090257472) (lf 130303739125901) (lf 130303739125901)) (node (lf 56630687948871) (lf 864776895597117468) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709958062288) (lf 135250333057056) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 7822122132367603810436) (lf 3424597) (lf 8707691955289546227748) (lf 7822122132367603810436)) (node (lf 7717953587) (lf 138548935098396) (lf 7717953587) (lf 7717953587)) (node (lf 1712209) (lf 116553870278696) (lf 1712209) (lf 1712209)) (node (lf 1941739) (lf 630578716770140168) (lf 1941739) (lf 1941739))) (node (node (lf 119309428007063) (lf 13087719478) (lf 1044949475913236548) (lf 119309428007063)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 8855355988668131672116) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 7969660049559096819724) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1105927) (lf 3195149) (lf 882786895388737556) (lf 1105927)) (node (lf 1368103) (lf 100066497314856) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 7527136356769936703512) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 747682759824424974) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3473717) (lf 972874282441244704) (lf 1171471)) (node (lf 26941189349391) (lf 1135019269370642508) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933703852101) (lf 783713199668396062) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990887) (lf 936839992360697894) (lf 1990887) (lf 1990887))) (node (node (lf 84023517546404981246148614) (lf 3539291) (lf 1108013062688784420) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 11677319208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430988) (lf 7896017206044386557996) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127639757) (lf 738665108095631368) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269899) (lf 15033720928) (lf 1062977068696698950) (lf 1269899)) (node (lf 31339638497305) (lf 14362001480) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164807) (lf 9298077853035035983936) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 7674584201973245181964) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 9002839851673342902292) (lf 11208351879)) (node (lf 26940786663433) (lf 1080971124496269356) (lf 26940786663433) (lf 26940786663433)) (node (lf 869299194305118384) (lf 8855446045267516456984) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832803997) (lf 891797948303196180) (lf 14832803997) (lf 14832803997))) (node (node (lf 82814444134824463330082835) (lf 3522875) (lf 1098986069003108384) (lf 82814444134824463330082835)) (node (lf 96218744414351) (lf 1135039055815114819) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 7896026205547059920926) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709733) (lf 936849885817864248) (lf 15906709733) (lf 15906709733))) (node (node (lf 118209782145159) (lf 3449251) (lf 1108013062823002150) (lf 118209782145159)) (node (lf 9002857885867424759972) (lf 112161729380396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 7527082325669036064814) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007367613317292) (lf 6789194527430081380360) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18144022421519) (lf 918841536568459288) (lf 1108015266275442796) (lf 18144022421519)) (node (lf 499763) (lf 123159530176596) (lf 499763) (lf 499763)) (node (lf 53332287348809) (lf 1135023662652096584) (lf 53332287348809) (lf 53332287348809)) (node (lf 729145) (lf 1044949472155140108) (lf 729145) (lf 729145)))))) (node (node (node (node (node (lf 286725) (lf 8389566573) (lf 9003074034455920082956) (lf 286725)) (node (lf 86441664369572614550798350) (lf 1134996726496591896) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1007679) (lf 138552827412566) (lf 1007679) (lf 1007679)) (node (lf 5973401625) (lf 1135039055815114824) (lf 5973401625) (lf 5973401625))) (node (node (lf 7305658333200028598407) (lf 3391773) (lf 1044943975133790228) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 918841538044854318) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115490054320) (lf 711654508266242076) (lf 106115490054320) (lf 106115490054320)) (node (lf 6510338135) (lf 1098959681194197012) (lf 6510338135) (lf 6510338135))) (node (node (lf 14161207443) (lf 3178821) (lf 1062958370958917664) (lf 14161207443)) (node (lf 1450033) (lf 94568200896536) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 864777995108745246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676933) (lf 936856485035114564) (lf 15906676933) (lf 15906676933))) (node (node (lf 7896026205551489900678) (lf 3391869) (lf 1044943977012838448) (lf 7896026205551489900678)) (node (lf 1499191) (lf 131952938975276) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 7527091332868290822190) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1925295) (lf 7305739390291907379208) (lf 1925295) (lf 1925295)))) (node (node (node (lf 1335435) (lf 8389402689) (lf 7674584203072756809742) (lf 1335435)) (node (lf 53330676293657) (lf 918841536836894748) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362575917) (lf 9297870665461944008728) (lf 4362575917) (lf 4362575917)) (node (lf 123159866687700) (lf 792718755695558664) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 1006739467) (lf 3260709) (lf 127553415413782) (lf 1006739467)) (node (lf 59926403915789) (lf 1135006070465912884) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 7527055294175667142684) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510288977) (lf 101163324604448) (lf 6510288977) (lf 6510288977))) (node (node (lf 117108525670547) (lf 3391821) (lf 7674593222366639472676) (lf 117108525670547)) (node (lf 132503030849709) (lf 95667980976156) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132620) (lf 1135001672419213352) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1892519) (lf 1098992668690514000) (lf 1892519) (lf 1892519))) (node (node (lf 31338296188937) (lf 1335336) (lf 1044953873154506808) (lf 31338296188937)) (node (lf 105015777091735) (lf 112162266251316) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206597) (lf 7084369478396991160372) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085497268139327664) (lf 1044953869933281288) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 8707800029585975410702) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 918821190502998046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 7895990173451506008088) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 882790748511567884) (lf 1810643) (lf 1810643))) (node (node (lf 95118293049483) (lf 3359023) (lf 9076861016248450646038) (lf 95118293049483)) (node (lf 130304007577741) (lf 112163272884296) (lf 130304007577741) (lf 130304007577741)) (node (lf 126458200121538) (lf 918820090991411228) (lf 126458200121538) (lf 126458200121538)) (node (lf 827427) (lf 828752501791981604) (lf 827427) (lf 827427))) (node (node (lf 1237015) (lf 3408215) (lf 7674737337554715590692) (lf 1237015)) (node (lf 16308953267) (lf 100066161770526) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434569) (lf 123151745400872) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 8707502788712033533960) (lf 1941613) (lf 1941613))) (node (node (lf 828746454143238280) (lf 1597512) (lf 9002983993249698086980) (lf 828746454143238280)) (node (lf 31339772813337) (lf 12885491776) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151126) (lf 9298239976024551850036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 738667307118886924) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1543626759) (lf 3211535) (lf 1107966880112705556) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 138549404860456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 8855301930079440338968) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 882783600545136654) (lf 8389369941) (lf 8389369941))) (node (node (lf 9961593097067773902854) (lf 3424567) (lf 936849882931986464) (lf 9961593097067773902854)) (node (lf 11142112670088899674150) (lf 131948912164931) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 99135164195684672269221896) (lf 7084324430306089467934) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 882802294390292528) (lf 1925283) (lf 1925283))) (node (node (lf 100615985504407) (lf 3490145) (lf 1044931881713664038) (lf 100615985504407)) (node (lf 134702591025331) (lf 639016) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704933395) (lf 9298023798844391161900) (lf 5704933395) (lf 5704933395)) (node (lf 139104396091597) (lf 127552475889672) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 85837127663781805736280084) (lf 16107724912) (lf 8707836094666878156880) (lf 85837127663781805736280084)) (node (lf 3825541145) (lf 116561923440716) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 7896161332227578953792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 1044926382410612748) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 155659) (lf 139104597409980) (lf 6124994650483552600078) (lf 155659)) (node (lf 999886538786652302) (lf 107212853018652) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548467) (lf 5829873772398985314328) (lf 1548467) (lf 1548467)) (node (lf 5973385289) (lf 1080981565829988430) (lf 5973385289) (lf 5973385289))) (node (node (lf 9740205143286557491204) (lf 3522845) (lf 9002983966861419020308) (lf 9740205143286557491204)) (node (lf 11745468587) (lf 1135002774548742190) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 774704900767809564) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 747682760361295894) (lf 6376054815) (lf 6376054815))) (node (node (lf 46731190509587) (lf 3293509) (lf 127557308121120) (lf 46731190509587)) (node (lf 35737416622121) (lf 105563317338136) (lf 35737416622121) (lf 35737416622121)) (node (lf 112713566560397) (lf 1080950779504295966) (lf 112713566560397) (lf 112713566560397)) (node (lf 15369543845) (lf 127556503167044) (lf 15369543845) (lf 15369543845))) (node (node (lf 13745439023113) (lf 3506557) (lf 1108013063494090800) (lf 13745439023113)) (node (lf 65424767508519) (lf 105564793733166) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 7822284274044454305838) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584194641) (lf 9002839845076273135624) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 7158066364012550996100) (lf 7584096321) (lf 1044931880103051278) (lf 7158066364012550996100)) (node (lf 10625756967207516209176) (lf 1008892084880957468) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8389107765) (lf 864774695634141208) (lf 8389107765) (lf 8389107765)) (node (lf 123159866671256) (lf 936833943771676680) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 11476787339) (lf 3211559) (lf 7969741119849947774998) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 1080963973643788342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1026932878448541828) (lf 810733699665920028) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 106389051217826615441096736) (lf 108856349032475) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 99516071190661) (lf 3359055) (lf 6789194542823244169252) (lf 99516071190661)) (node (lf 131953275027628) (lf 10469572636) (lf 131953275027628) (lf 131953275027628)) (node (lf 43435743043599) (lf 100060390408232) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957033582820) (lf 134155989114996) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 84628054252200188107210760) (lf 13087637548) (lf 7674737355146901635140) (lf 84628054252200188107210760)) (node (lf 135801968418967) (lf 123157382692916) (lf 135801968418967) (lf 135801968418967)) (node (lf 8117540287063797563540) (lf 8855301945472603127860) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662547) (lf 1108013060809736200) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 1099005861957632014) (lf 10000375941)) (node (lf 125905692565637) (lf 963857187447791646) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592303) (lf 7084360455804573614104) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 1062934733606715404) (lf 1827019) (lf 1827019))) (node (node (lf 112711552966797) (lf 3178801) (lf 127554354970656) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 138546787188803) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 1134992876326420508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 106994141370981130044981282) (lf 127554355945508) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 47832447000599) (lf 3539287) (lf 1044949473765752868) (lf 47832447000599)) (node (lf 64324987412517) (lf 10603839518) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192777) (lf 6641611587432091074604) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722466349) (lf 7969660047360073564168) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972878684850651272) (lf 13691805772) (lf 9076861041537218084932) (lf 972878684850651272)) (node (lf 4362543159) (lf 117660629778496) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415315) (lf 8265006136212335362102) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980628) (lf 882782497342226444) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4764917767) (lf 3178773) (lf 9002749779680795328532) (lf 4764917767)) (node (lf 1035923583015338118) (lf 810742501865848876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 35737953509409) (lf 1080947480969412632) (lf 35737953509409) (lf 35737953509409)) (node (lf 8389369885) (lf 1062934733740933134) (lf 8389369885) (lf 8389369885))) (node (node (lf 783713206178758790) (lf 3277113) (lf 1098979471933243424) (lf 783713206178758790)) (node (lf 97318524510351) (lf 1080980466318344259) (lf 97318524510351) (lf 97318524510351)) (node (lf 7181295691) (lf 9297942726354516951070) (lf 7181295691) (lf 7181295691)) (node (lf 1876069) (lf 127555161251888) (lf 1876069) (lf 1876069))) (node (node (lf 118209782161559) (lf 3195245) (lf 1044942876830105638) (lf 118209782161559)) (node (lf 103916265447589) (lf 16107044904) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 9298077842039919706156) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590573) (lf 7674584199774221926408) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121506572181645) (lf 89620398538776) (lf 9076861048134287851600) (lf 121506572181645)) (node (lf 106115288719513) (lf 138552156323916) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061472918) (lf 9298122889031309770816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974965) (lf 1044936278015410188) (lf 974965) (lf 974965))))) (node (node (node (node (lf 1204357) (lf 2023647) (lf 891790796242812942) (lf 1204357)) (node (lf 35736342749213) (lf 810737553593761820) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564843) (lf 7526974227183351070744) (lf 1564843) (lf 1564843)) (node (lf 53332287234073) (lf 9298240000213807661152) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 9740205152083657170948) (lf 3473695) (lf 9003074038853966594068) (lf 9740205152083657170948)) (node (lf 8633859947400709554314) (lf 918833285130903604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 954848888546983964) (lf 1728707) (lf 1728707)) (node (lf 15101321375) (lf 936833944711200790) (lf 15101321375) (lf 15101321375))) (node (node (lf 46732801187861) (lf 3227975) (lf 127557845057568) (lf 46732801187861)) (node (lf 62125695672361) (lf 116558433779736) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912724033677) (lf 1008893184392675358) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798631) (lf 127556637646918) (lf 7986798631) (lf 7986798631))) (node (node (lf 31338296188951) (lf 10201096216) (lf 1044942878038065208) (lf 31338296188951)) (node (lf 93696104730989123407855654) (lf 116559910174766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 954858784151896110) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175177905) (lf 8707745983091911983112) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 9002839848374808018958) (lf 2483101701)) (node (lf 1368227) (lf 1134992876326379548) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 7084324427007554584600) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 1107970729612066824) (lf 778323) (lf 778323))) (node (node (lf 24740957888523) (lf 3326247) (lf 8707745990788493377558) (lf 24740957888523)) (node (lf 97318390292621) (lf 105558351306816) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834058006599) (lf 7822239228152575868956) (lf 47834058006599) (lf 47834058006599)) (node (lf 1013431976714764496) (lf 15570526240) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117110136348821) (lf 3244369) (lf 9002803831672416895012) (lf 117110136348821)) (node (lf 1466419) (lf 117658213859356) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720623630) (lf 1080969471201902632) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16108036326) (lf 1108015258960576620) (lf 16108036326) (lf 16108036326))) (node (node (lf 119307280507029) (lf 13087703092) (lf 9002902928456405270596) (lf 119307280507029)) (node (lf 9076653869361651925158) (lf 12214403126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 954862082686779444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1108019665060905138) (lf 5534689831825006821388) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 6789077440436839301140) (lf 13221666949)) (node (lf 1026915284114751620) (lf 94568939094056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228243487) (lf 819738700300075032) (lf 4228243487) (lf 4228243487)) (node (lf 1663131) (lf 78073580224526) (lf 1663131) (lf 1663131))) (node (node (lf 918828892453707914) (lf 3375413) (lf 1107976775717404704) (lf 918828892453707914)) (node (lf 8707709976289488437388) (lf 1080976068271767619) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933703852103) (lf 1134992876326469660) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876163) (lf 828753601303609382) (lf 1876163) (lf 1876163))) (node (node (lf 47832447049751) (lf 3440987) (lf 1044953871812329508) (lf 47832447049751)) (node (lf 64325255864341) (lf 131951999451166) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353741) (lf 7527082324569524437036) (lf 132506252353741) (lf 132506252353741)) (node (lf 110016824881924623227781164) (lf 6789077433839769534472) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1286299) (lf 14228676692) (lf 1044953874094030918) (lf 1286299)) (node (lf 35737953542185) (lf 13690830920) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415303) (lf 7822338327135587500096) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298262528114529304756) (lf 1098955282677235724) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11208302727) (lf 3162391) (lf 7305739396888977145876) (lf 11208302727)) (node (lf 31338833174565) (lf 94568939372588) (lf 31338833174565) (lf 31338833174565)) (node (lf 96716463925156082222497824) (lf 1080947480969461784) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15101304989) (lf 792718756500865044) (lf 15101304989) (lf 15101304989))) (node (node (lf 95668115988614) (lf 3440955) (lf 972885277557686304) (lf 95668115988614)) (node (lf 11879702695) (lf 1135030262339436640) (lf 11879702695) (lf 11879702695)) (node (lf 59928551710789) (lf 9297969747952281223198) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852564549) (lf 882806692436803640) (lf 7852564549) (lf 7852564549))) (node (node (lf 100615985488007) (lf 3539315) (lf 9002983976757023670310) (lf 100615985488007)) (node (lf 134702591025301) (lf 100067101294636) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369477) (lf 9298239971626505338924) (lf 48933972369477) (lf 48933972369477)) (node (lf 8855504637150434525356) (lf 7969741112153366380552) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 990895282651873420) (lf 864774695835664408) (lf 1108013066178445400) (lf 990895282651873420)) (node (lf 105565532897432) (lf 16107044942) (lf 105565532897432) (lf 105565532897432)) (node (lf 48934106603593) (lf 954875276826345544) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986683961) (lf 1044942875085275148) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1204359) (lf 1024097) (lf 1062927584633028622) (lf 1204359)) (node (lf 53330676293663) (lf 89620667236380) (lf 53330676293663) (lf 53330676293663)) (node (lf 1400987) (lf 7084261376612771282968) (lf 1400987) (lf 1400987)) (node (lf 123709622509781) (lf 698140414741495816) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 83572078723204) (lf 3277089) (lf 882787994900365334) (lf 83572078723204)) (node (lf 59926403964965) (lf 1008905283517022260) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926090784102505085681668) (lf 774704903049543708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 90170355646496) (lf 1843297) (lf 1843297))) (node (node (lf 83418980840616371656237060) (lf 3375433) (lf 135255500439584) (lf 83418980840616371656237060)) (node (lf 11216124835161333678124) (lf 138548666662936) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130305886822541) (lf 9298239963929923944478) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257863) (lf 1107994368239648838) (lf 15638257863) (lf 15638257863))) (node (node (lf 31338296188949) (lf 13087506460) (lf 9002902921859335503928) (lf 31338296188949)) (node (lf 101717107957927) (lf 138550143057966) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237781) (lf 8855355985369596788782) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057856721) (lf 9002902895471056437256) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8707745986390446866446) (lf 4630618117)) (node (lf 29140078370853) (lf 878296495940796446) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 6641611576436974796824) (lf 12685058221) (lf 12685058221)) (node (lf 1007699) (lf 747682759690207244) (lf 1007699) (lf 1007699))) (node (node (lf 42334217805837) (lf 3440941) (lf 9002983967960930648086) (lf 42334217805837)) (node (lf 103915728511141) (lf 1080969471201927232) (lf 103915728511141) (lf 103915728511141)) (node (lf 47834057990151) (lf 7822284264148849655836) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709823844560) (lf 135248185573408) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 7822230220957885309074) (lf 3473749) (lf 9002839860469435924516) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 10603528222) (lf 12282405043) (lf 12282405043)) (node (lf 44535523156041) (lf 117653516124200) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726091) (lf 1044912088490803208) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715094446217) (lf 12886237248) (lf 8707800059272789360708) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 1080962874132250676) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 1044916486805815308) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1006706695) (lf 3244301) (lf 972858889278324756) (lf 1006706695)) (node (lf 30239724216359) (lf 116559171977256) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581247) (lf 864774696573861912) (lf 1581247) (lf 1581247)) (node (lf 6510321741) (lf 747675611723776014) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789794827) (lf 3506485) (lf 127555160375328) (lf 43432789794827)) (node (lf 26941189316623) (lf 116553870327875) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120437257) (lf 819741997224230942) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 127554490163238) (lf 1892547) (lf 1892547))) (node (node (lf 84023517546408279848181766) (lf 3318163) (lf 9076861023945032040484) (lf 84023517546408279848181766)) (node (lf 93091568025198314593337364) (lf 12214255656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16107962577) (lf 8855247897879028072492) (lf 16107962577) (lf 16107962577)) (node (lf 139104127639725) (lf 828737101985218568) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1286173) (lf 15033172035) (lf 1099005865715728454) (lf 1286173)) (node (lf 3825639465) (lf 15033172040) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 954868679756595264) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 1044925282898968588) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 7305793440084505690132) (lf 13355835527)) (node (lf 31338833174537) (lf 1135001675037114412) (lf 31338833174537) (lf 31338833174537)) (node (lf 869299194305118384) (lf 9298239960631389061144) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16980353229) (lf 936833944576983060) (lf 16980353229) (lf 16980353229))) (node (node (lf 10134659219) (lf 3350935) (lf 1107993268392067104) (lf 10134659219)) (node (lf 11745452199) (lf 1135039060579942512) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162573) (lf 8855256897381701435422) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443580645) (lf 127555698122808) (lf 16443580645) (lf 16443580645))) (node (node (lf 6715326495144419672198) (lf 3539321) (lf 9076861025044543668262) (lf 6715326495144419672198)) (node (lf 9002857885867424759956) (lf 11543363628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 810743595673223214) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974507) (lf 7969786148149640167432) (lf 1974507) (lf 1974507))) (node (node (lf 34636696838159) (lf 83568118751256) (lf 1108019664321953908) (lf 34636696838159)) (node (lf 499755) (lf 131955623329876) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 1080981565829988424) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 8707800028486463782924) (lf 1693418338862694456) (lf 1693418338862694456)))))))
set_option maxRecDepth 524288 in
private def p34640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128a2f7c7870dd917b62f6864d0bdd49d60429274a6ef15a42f553758f5a1c2c37653738e16168496e496b892225aa9b8c19521994dbe24584c502b64d5448c536d8e2a1704262536b92be215a1dec1bb25a10eee1dd841507794da60239326a6cf019c0fe815aa6cb1bfc39a536384660b7c13180e5116322c49b0c97910d14d7e00b801302fd4d760098180a6b708cc13f826326b34be404944c78926131a9abc15d11664d564b9887a870b01fc2654381870a103c1c053538ce21a4c35b5257810a495a9a8c1690d3617aa9a7c12d0cfa16c29a6c5d7098d4d2e380872ea69319140c3c4651035060e0c3801f03054d1e7b390cf050a43aa9a2c23500a2094a9a1c3e707c6313a3ecc0ff02751f4e3ec86d50fa51df601280c924311de63be86d30ef14d064c688c192ea2302462c90511894cfe14682eaa67b1c3c12d533b8b36196299cc0a901a14cde3d687d0a66b104c206869704254cce1c183f2a66311841da532f81fe0602996c927131224c2995c45d09010916118803d054e0912994c0a901e54c9e05480d4a64b1eb43ea532388ba120a917c1d9245e196235fc0f3052202a416a46bd8d7e191435e48fd8816241447e48e792fa239a990c4910e1612cc33e85ab24054c7e0eb81f6a63b02a4069531b83ba075c06953198ad61eda98bc0a901e14c5611c8291005d4c4e5818b0104322c6a974c06525d14c461c78264a61f116c23e530d80421bb2985c7192613122c2615307891601c42625305867e1082981c05702794c0611b87270dd94bfe031806522e14bf611981950726023497dc26525f303dc42752f7820e17442b952f588261962979c2df17294bc69788bb30f762eaa978c7bd0f7e3002977c0911147228c976c98310a1234e4bc88d2a5d7260446752e3a5b24b8c04852e98916130c973c09125cb244c971c981109d4b865918219167d4b7e1478304927b25f449e52dd8922013425852db97a62cec10b8b56a5b3122c11988ad122609943ee84c49b93085c59f4c99992a152464c497b87aa0f946e44845908a25ea96bc48909414b564c08912a5a7437c86a8275219d32e61188244990b32e4642821b18294b4603a809aa0af06740ca81a720ad4b3e5818217161d4b360fe8b3ea5972c64586815716054b2675b8e81033a063471980751d3539c67388e1f031a3872738c19d032a39c2963c71b0e5d4b1642f88a4a5871e2c1478420a5831ebc32c52bf8f96204206dc0ff0279035e06b801501b548562319214a57b1a643f4881aa577074c22a814b04094ae60e9845701c6081a95bc7c70f861bb2108c1d904214ad622f869510361c8c21e867510261cf40a252b38b8e4ac692a8894a55f19fc40941459022204c3d687050dd904fe09f80170289121e11a804b0e1a0dd412c4485890e103424240a38146004c05052ad80ea0282955c057095920de008883710694aa63a184f2a54f02b428680d4899f020c267523d864a48f2440c97d1101133e24985e50e52133a952c70109554a8e11b92a2a50b124c94252a3875209c243ac5a50c5104664548119107f20fc43a45a78f4a1cda2ccc5990b4e1962950c2370e4209ba94fc7ad253b0eb43f6517d868e1082266c4930e3e13323fbd1750fee45f294dc33f076d4a6602b8140a52f03fc0c248ef92e623ba264c49309914a56248823500b200ba949c5690cb121c64c18870a5231c3c02c84aea51f257c487528d8f4a0cca945c98311454a263d687ec8993176426452878e3e49ea942c5d9099922ae02a83790281210e42188aa816707740595283816203c2940c493099149ee24984caa4eb124c93d47d786d61c343d887d6912349d4448527f8a6649f64238896a4f71cb426552798e5609c2446c677111949de22281f4925f24bc93ac99312c1049e09a8127005d07d633e81f4a4e719e42d752718e5249be24984cea4db124c935c72d099d49460eb925084e708dc3968272a4d310ec241526788721202932c90b10bf25e442f5263887a120a927c1d7249d49864c9892ea4bf2434439c97310e525c64bc8970a4bb1eb43e748e18ce6148a425c84b11c1496e33a8443102549664c18908a4af1cb413849459326251249ac88712c5211e4238934917b262445e494d92d2253292ac8451291494e4a6896911d5491e0eb9246a4a31a04927c43b03ed4936487895f115148163409204a497236c4be8888a48f1a0c923524983b207740785247889207da922c73d0ee9490e46d897d1315490642288e7073148fe38e872e8e7343ac88b87f7223d1cde39b86d10e71263e424898ea47b10e423e523b819a07da91cc2390476108291bc28f05a548d6039809d002a03c2919c44d242d48c648188879312221a917c107042123664c488d8a45b125424b8658a4570ce41af52298bf215942c552278aca171a912c3632441488e19f9221851e10fc210521f83a219bc0f3521d888204ac901484d909a25142e3521b96220884597521983ee07cc2208140a42f0ce41cc521583b2059c10852138dfe1cba4b5c70b096103de4c088ac81eb03d400e80f6906720cc4b586ce919725d446548c79326231a908c0ff005d483e0ec8212a41b15a42d849879312261a905c9012413264c448489992d22262903c43708f948160eb80cf111b11140fb4849909222320fac1d7025a07d2901c1d703e9) (ReplayFast.packedGroup 6 0x44e23c0c7310f021bb218fd40b228600fc390823704de0b6424587370e6a1e3437e91510a021284487895f11aa4e2489882a527660c7aa07c04701394bae131832125d622b2a06c459076a103c23e540b8e424f8aa04c98110ed501e36386c1071a0992313c4910c4d4fc62d185a527e2450aa02c5db075a060aa01c36705de1082a00c3ad07ed4ffe1b88365084117569c585d5012f08cc04b53fd8f6a10820aec0fb02b94fe638f9284a7ef0bd495053f38dbe1b8401746f185b203ca2eac5d51235189e029851f095d147628e850f0cb117762ee865882ab453c0aa93f70c4e4fcc893827d22624fa437853eb85de0ae405782968de3455437791510de21bcc8a991430e6a1b749fc93eaa7f706d41fa53f9892216843ea92a50f9e110c95753f78dde4fd638e8734a7e71bbc3908734a793018c1c78265115a26044278001012206ac9e453f18dee454a971c7b10841189e94386c1228e01949718626a78f1e8439853c58fea44e29bec2d90f264f42313c6270dde4f1a9bdc47107d1189e8a886f322861244313871f0995189e360914700ca189c971c7210e3a449c8aa937d274a4b8a313c06522a21bcc8a186f122a61bbc36286c10c4e45349bd885911fe24749c591550f5a4f129bdd37b00014f1636286c110b2215c47f895f123a22d426293970b7216f49e291268c4f019424893a50b42024425892a510b2014c47f891d098a16e431386730a4e08b632786ba82ab453c1168154a7bf066c03093dea7df066c38a8004a7db1c7c39a53eb8fe645329f4c7a10e6d4f9e38f93e38e021cd29efc03926f24f5e976808ea72b4eb489c422da50e451c9eb91390e3608b2138d37b229908b6138912704fa44c4116914d26f609c4893827d22624f0413891270e324f7c0329395011e1e6c01c87310e02450a9cac48b10b223fc48e93e3272a13129efd37b070e001485683ad27810016032848b0b7a13144898919130225cc427887b000908b6116818b27be0fd48668195033a42b4835837701fe454c0c285db27c94f7e11693df0e6a1bfc8a993e58fde45529efc3ad26e242b2116d3a504e2449c38c80650916023c42c885710a623fc4af8979123a22d444e84c50b724f7c9f187ed22aa4db485681bd07ee060c316846d03f61a7c11690cca7c71b549f0c79b0e614f7e119838704ce0b649eec79b0e624f6e369878a84e3019424582370e424a8c13890ad070e0eac8aa936d0b82244c48c898112e6213c43d93db229a066c002c08f000a05729edc065274a4dc404753d9804a03629ebc27f050e449c9c49130a6231c7c37e8730812f1c5c98840958e7a1dda000c0950002025a9eac3ab04e14f4e244803909454f4639e878aa52f06d494b53cf8f261c6c3c553cd8dfa1e4c96353b589224ed29e5c7930f154f269d2914ca78f1e4c39853c58fda0ecc8564155a29e4a1c0aa53b1891200e425193790afe4ec48a9837720d54f0e3cd8736a7831fcc8aa53bf910e224a976d2ed12114eee01c9378a76300e425193790aea454c37f9324a75b1ff48a6539f84661c5c1c9826491e307f48664155a29e451c2458065273e4e94048885910ae23fc4af891d116a05541c392d9224e23c489c83ab075245549b690ac91e301948a793a50122216447f891d09164eb4856936d0332215c4af88b502aa0e1c96c912711e221444c1890922aa453c1c3848b27124ec489853b580ae12c29d8c7fb08e2454c1f486ff0f5a0d2c3ea85750b424ed29d6c065274a024442b895f116a05541c392d9224e4eb49d4c7f522a94e463c68730a5b308cc38c826482ab01949d2809110ae257c45a885911fe24744288983106a122c96c90ad26da45549d8912704661c649c88265098a098c898815505b20b7c0089027014a206440b821101f14b66427898125b244e40de93bb2752449c9dec72125454eee42b895f116a4eb42ed9127030a08cc38c9391004a098c89882d905be03cc81352d9a776455438a92d92762449a9ddc71d0bb61fb43d693b98ff6454a9dbc5750b464ed62519142a76711bc86653b18e424ebe11b8270a75b1c8411b83b304e14eae3c8847106414e960188039006a4e929d4c7190916216447f891d098a16e40c193a788d61a7440d53a5a0d6450c2d193a389221c0425852fb846606641c692fb01294e860d390cca73f451c032914d0ffa44e49cf9127046e1c849518271215a0eac0cd9155012a4b949c5539fa29a451c9cf937ca7231c743cd9390a73f1c74032937b012a216442b88ff12be247445a9397273b1eb49cdc7f922a54e6616f8262a72f122c119871904ca13141c393958b721fb29c9c2d901f14e4638c82330916216442b88ff12be247445a84c504c616e416c938ea6fb451c8a6806522aa4e2c4898981109e4df29c7c7ed271b1b8c3c54213a19a453406e80e310321af410986ab16a94e2e24587150b7613129c4c2f725414e1e0e280a2a70b11ac34e8210a667118c99953838026008c38585a109610b1616282b708414e06009801f0b4a0ddc0a0537f8e461fb22eac95f116917460c581c5037e453483585bd01f64dba109cecd00131a7410940078baa174432c40038102449c04191470e3201ec81380030002001c00482df26c6098c0fd88b711fe247426285b90b76060c1d69154a6fb02549bdc1a921994de624486f70afa)) (q (ReplayFast.packedGroup 6 0x4baa38ad139229e1c5438e873a8f531c0436447538d2a1aea39dd36527711c569e291548d93168c9da4371932623cc20540a190f625cc42a4003a29e0284001837100fe409c03c8f6f010642b404291270e3e017400980230e2a453436491310f364f7c39846c98e2a45340cd827d05be00249ef80010726214442b91551306257c4b78909116a235406f86c90d824ec48a184af0ba213d43c687930642454441087528e2b1c7c9b291530bdf4d349f24371810601e40428f6f00ba01fc8139127227209fc8568199071a0024898879b06e1174638f934a86e344e438f872f04e31bfc9dc421384fe4bea004c23305be000497c82608007028402e914f228e084c001807500ee01cc8569127204e1c6400480a28457117c241415b81f6064c007c57f00860472004c8f10ba1001617884208007453c0508f6f045609c48a780a104263dbc0079127228e1c642f78005000644c4115807b00ba0084009801f003a3b34866819d20d64e048a9815b07ee11e400493e483ef1b6c39840098bb600240c1415b9ede4e9438c823309163b341c383a7075a0e848aa87a906e20fac23d8141027610842cf93f102b607dc48782c512be25b445a86cf04ce1cec16c829686e33b341fc837108421c6c3cd82f10e8a1e2a30ec79b0665000e03d902700ba09f406f88ad1302213c04893a500064532115c00500f6409c2f79147001e449c38c8f6f04260174115914d0c3a4f0c898461d80f6409c02e827d00064d6406f422ba28e4e9404787190916216442b88ff12be247445a84c50b721c6c06f91310f361cc436a86d30c5a1e2c34a82f9253a206a06fc23304fa4e62002cf6f215a4dc400790ad224e084c02e80df228e1c64245914d0b7a1314489898112a2213c7b78005011e0e4c01a915520d6187486640dfa19a3dbc9d2800f010e42b42f79147224e1c64119848b00ba004c00f808f10a2216442b884f10a6260c47f895f130225e4484891d116a21dc44e936d098a45542dc80df20d6056c09e862903be1a7c11581fb02ae03d416c82668bdf062c8a3800f224e1c647b78213091601742f781bd02d606d48a6906b006a023c42c88ff123a1314434939a8bdf062c8a3800f224e1c647b782130916017485680870bde45342de84c5122626044a890cd03924f0430ed14d0d5618743fc857522a61bfc1bb93248bdf062c9d285ef011d0ec638e83b08bdf070c83590ad03161c64245885910ae213c47f895f1302247445a887726da13148aa85b901bf1c7406f838707631fb436a873481bf03ec38c823304ce056416c81fb01e9003e7b7821300ba0084011808100fa003c04090ad0762453403e902704261c848a3805d004216f40cd8ecd01be41ac2f783f507ee09b41b2837108b60bfc21045ef870e0eac9f7915487630204856937104264e9403e9027010242b4390914700ba00842458ecd011e216447f891d26da45541d583f507ee09b421b845b05fe10841b2834320d61fb42dc80de801f451c8568f6f204e0ec48a6818b0e424f7c8668835070e09b416c800f0e2a45549ce85ee906b42b481390cd03fa3b349f79155075609b45a384670419037e01a80fb01be023a1d8c18b0e424e940e1906b01f6023c06f85b90b8245541d587ed04da1b543c287308427084c03b80750e6e449c89c90ad071a1e6c69a4213a28e3dbc1099395227201741d8808100f6449c81393a527421c6413f848b26b6024c16c82df10b2215c89888ff12be1e6c38d891d116a131404b92d90b7245541c3938e87634e9489c805d215a20d41d89126906b0664a0a43b1a27242b40cc93a509160174009801f00fa409c86681fd011e214442983b1130625e4484889d02b604f40ef84730451175637e873d0f261dda0add3f1276d037e427898110ee216447f891d10a2260c41a848b098a056c26086cd01be00421d8c72126ca4e22109d14700ba0ec4040807b224e44e47b7827f204e4e5c8a685d522aa1c64119818b0002216442b88ff12be247445a930b0426098a9cbc71904fe08cc0c593a526b6024c16c82df10b2215c89888ff12be4f2438d879b123a22d48aa938d272d0ec68a381cd00ba44e47b790ad2826449c390802107620a1c89894190e4209a49ee43b1a15a01747b79413224e01f481390cd03fa122c0c593a5011e216447f891d26da455439080211d9a505c1d8941985ee09b21d8c07d0762083459f5417a15a409c86681fd1d9a44c42378b3f16c21174106541584fe024c97c9410a7bf1c0437f914327be454aa09c27f0e324beaa08c38d25b150360e085b68143453c94380a0a4af08dc92b409f8366027a2dbc049013116ce2d986470b6d175603885d4a71341ac89c915307020d5c628431f8316028a0aac6970d7502868a781551ede028418f4fdd807e03ec2bf81e1023521a62dc85bb22aa1c74944400f80d6122c2de81fd098a4dbc48b800f12f221a407240a19d9a0274050804d0092011c0e2914320d63f748a690cd0afe07845ed93b3165d12c624884b0863f0c7c3779388a7534c240749361122d4e2689c87350e3a4ea218fd139063e4e2485653b38cfa07ca9d6c6ff247d4e2605081bb27590c7e89c831f224e0e3489c809d16c62edc02483df07c62e945e3833f086e0dea69ad0cd224e44e4898827b08de34bca068d34863f451ca078fdd063e) (ReplayFast.packedGroup 6 0x2ec8d68353048e229c43993f7023d02ee37d857f0086122411982d7218e448407d806d12ee21bc41f8873106222a44868cb901761292a02c07301394fe6039804901394fde0f09120a7e304ac2208681240543360228951048e15d486653ef83fa4d6459f452b91ca0e62292c5250c9214aa9f5c71900e21bc607b86f104c5260e181826a8b3f0c0c4c145978b3e165a0acc0fb032205629f2c575069604fa9f1c3ef08f94f8621093df857a1d049e253d5867e0dea9e4c34726314f1e3a293c581560a5a9e0c27b12ad31ee30c85ff18f5499637980a7007e0a94062926525ad4ef637e92c6a6cf03ec9b353b988ca10829dbc67510194ed61d08184a767116c24053b18ce216ba4c9c06913254eae30c85ff1631054e0a98836a74b11ac9d0c69d241d4e7637b8950a7370b7c1315399809a1c0425748b185be22c260ec1fd18394e5e10c821f165e2f1c9cac43b24054e3e22e820ca7132edc0ab8bdca70301dc04e53759786055c60253718d3a083a9b7c68103e54db603b8988a6c724dc485535b871a2eda9acc697041d25ae2d5896aa6af01e494044cd80f213329a9cbf910422f2a9a6c71b27c502ce27880b29d973b2c32c533d89fa4b5a97ed14b09a2451291dc0750139264e999871905be264a919c697241d486605381e10076030c117889f10c1455633b81f29fbb19cc35d48b181d222c41314993923a22dc131498985ee260e393826e802321cc008496fa45a25ba4c0c06125f9002613e800880df01bc9b7497d80d24d8a4bcc1d7243125de0d08fdc92eb12448aa4973808e02624b6c073013125a638d93e081bf018c06f496780da501a4afc6fd278d2576248937492b3122c9b6495780e250420f3c1d103cd08060e98200840f074c10349558d0248ea404c8011011090e1188242849308c4124424184620902123c231048d07a60e881e883d707440f541e383a2078a0f2c1d103c9127e244849e894b12242524905878648ca104c1d3041108160e982048407074c10142678466099a130c23304c1131624584c484c708cc13144c18916130207ec90501f923b648288ec9137241444d488f920a223a441c905110525064b48966925b25a44a048ff92d224b2420c8ff1081216647f8858907b257c41e491b92be246a435c95f10d5218e4af8862925725d4495492392ea248a45cc975117124864be892091b725f446d48f7931223da41dc9891075249e4c4892691f3264c47c48e39326238a44fc973113d24de4bc8936913b25e444e485d93062172418c98110611eae4bb87aa8d9f25b4367464392ba190a4a9c9570c8523ee4ac864291f3254c32148f792aa190a205c8fb081523d647b840a90db23e4205483b91ea102a07ec86d01f9004641d8010907320e400848319062004241ec83d002121064208010a6771b8c3ba53338e3201c42969308a617075c9d952fb8e4a131a97bc1c327014bae30f9352a5b301c496c438589260e1295ec2352679091637a8244a573125c97b52ad80e24c2a954c49525514aae34892b8a54b1244955523d88b648f2264c08309914a8e24892a4a53b0204951528581064a12446c1d7111904260ed8108852f08e414b426f846e09ba136c23704d913ce24a84f283e3075c0f841f383ae07ca0fcc1d703f1096e11a825a84b308d412c4255846a095212bc23504ad09ae11b826a895b124425644b3892212ca1a4c23b069115ce24b857284a708d4129420f83b2083a106c1d9041912be24884ae8957124425543b381020eca948c0812779244e11c8912a4f301f49fb526b88ca4af2139c08504e5488e2489290a04701ac0389022a2ab145c257515387ea10dc1fb51518ad2179a8a7c161005d0b5e0dc92ac85a30b4420882d6a24f042c0e5495b8c86102c893895aa29b029c074514780f2450e392927aa273105420693328c4f1c1c313513188c2488a893c96911f543361a58140a15b01dc26548b791fe22da835c6470bcd24262788526873f0e7c21048cf80e6409a2c1c04d077915ee0c2802501e5130e05880f289471c8c39e86ec8943010c24588af116e260c47f8909123a128425184c50986160c2bd868d09da190c46785c6a04f02647b7c01501e50ece11b83b324f10eae11b83ab0e5609b23bec6810ef9132e11b84ca9d9b1ca49a6493b931224ea69ad23108ed25be9608659020e15ca2d4c5a92675254624484a29293124c042926a84cb08cc13249138e824faa487c443084123ce01a81a5012523c632188cf929225f44ab48ad80fe49ba2f7c0390121178e21b848289971cac9ea4271a5da024a001d14f04e21c7c249800309963dba2dbc1bf0b6d000e8a782710e3e124c001936527ce454c8a184e10bde45322eec5e30bb921de04193f88b2f165c32c48578e3e1c5624984cb80f2132a138d14f0e36000c8a788571ede09c48a393e32286134c9c3914c84e3453c38d871504e244c238ad3c3229d09c689c914f04e21c5442b8f6f00ba451c03a90ad00ee449c13d9411115a26044678073204e0b7c8a7872f0f264eac8a84857a29e1c6c42b91468e2b451c001871510ee453426d84d31ede450c43dc04d013921964c0886490ef4e1c8a7871b10ed20d6032818f01f620d243bc8571edd0c7607c82d9063921a60de940490af453c00184d527c6450a41ac3930b824d5c96c473b8466))) (q (q (ReplayFast.packedGroup 6 0xa5a073d3090982039c3668152a8970bdc39393dd23f9512637186d30fa9511e0198090a88b00cca21c05f0121510602a837919f950fe1ba8258a87b016425845d38ba6173432c483f907e091aa1dc4f525ad50e62d192a4a86f1bec96b8cb909ea0a6499354358e0225d2a19c05712d525d60298974a86319942b288fb8a0e24ac47d542f8df24d6a01dc03b22bd50b60088fb1006200dc01a915f213250ae381942986e60962a0fc355283d509e0088fb1012202340d58199034647e4863909910ee1ea48f184d5239d50960419286a8471bec96b54218e3e0e12a0fc6f9048d507637d933ca8370cfc1dc483f907e0472697c3bb071a34baa0cc6751025505638f9364a80f4d9490053ef89c247e269dc0111f62063c0d290c710ee47e2618c7a526950e9e0088fb11e6a1c0c12c8257087e30c48638d3b22fe09fc13e91ad23220ad41d34d3b810200ea1d3cc31218e062c79a8363084211e41d383f6986300447d88199031e46b41b99098985b0214943486f810a00ea42dc70327d9160e396826e80df0ad42104011802201bc9c391ac80df01bc2c1886e80df011c42d806f002202741de8073218e44849f790528b07216c03791fd0782004438087a928164b742c1909922fe0eec31290c703220e34616486fa012216c037940723de00448fe91cf0a4a13f469d84d123c601e443b84cd281a431c3119099032230c242dd1fd280e47bc437905310b62d9c037d1fd00de464479a828104f6457c44f917e90df01cca07807300de501c8f7886f282a505e025809ca82b4644804915f05a20a845bd8545170921be8fe928723c6501c8f78bd909a221baa09c04b04ad501e8fe87fb24021bfc9fcc71b27831e64397536780e602a49f5535b807a0a8465c525f80860d4c12346f18de2228291dc06d071a0992898c58b224f24f44a94cfd8e1a096248cc72126c922de32285ea913f012c03b803a90c31c0c12b485b8a5a497a362c1fd014e0a8401e8067046203ec0f080c110b6218443188651062227c45480e50d8a08a41878cb88bfb011437d897706a616064888843048d00468fc806f232200442fe91e30b0224648af88b7006201340248047239e426480484d30afe0a8441c49d983c22c924bbc57f12a1246602588b7a4760042453d1ef0d521af45b6458180ea01bc8c88f35114e457c025815b235a09ec2c048a784ea0a048fe917f252246b22fec01123fa01d494340118022402402385fd27f121e62a08b148bfb431c43c90530022402402391f90bfa4e048bf45fd8b7a019c023806f23221c648fe85fd123224749aa88b7278246b4051818b037e44849b390988bfb16f426285fd09a647bc8e7870112e921e60089009008e50122fec5bd09ae1312008d1f9002217f482948398df632e492689508bfb01cc05a806f23220274026804b239e457c16882a116f6134c45391fc8b0347f48bf803b8e421c0c9d7826f04b244c412b4011814601bc8c880dd218e47e40089099037e44848d6846f03fa00ec2428b48890f105c169403b841a083c9ac845d0d362f1c5e885fd179d00460c5806f2322029c8638067016a03ec01d912722420784008915f05a208c415089ad0182046e42f88388023431c07d91f90096121c04e920100f216048f185ed0236122c2de89d9002101be037936d22fd1cce3d28732832701dca0741198e1e095a05dc6a90aa501be03780750232027416b804b235a457c13b8b6280df47f4863925f12ee426467e91f9032603ec08c80bb20a61c642de806f03fa44820adc075037202620acc3bb26b50466051887922be04648e786fb02b64e1c8d6827712ee42640218353048e2284a0480bb20a601a40dd9121218e07f41c6815890f325dc84c8119239e010c244815b270e46b405d905300d208cc02583bd218e448407d838d03fa05648fe88790e0620dc12b80a70582402208cd40723de056c9c391ad04ba25dc84c811922be488c38785170b064b7480490c707764c2c890838d03c22caa08cc9772132501c8f7815b270e46b49b99201009a010437c827723fa1c0408c89752011056e0ad91fc8b6701e443d415ba3f2501c8f780bb20a601a4119897721321e94a0891cf09a615fc8f180790e3e0274399804b008e1bfc8af9009240216cc1ac80a702b6431c16b83811755056e021848901f600440ad54118e0225a2a03ccfd23f2135c92f91fc99fb097405d9053270e028c8d681bb2242431c1dd847303fa0e345da938f168d25de4bb91f90382028a4bbc04912ee431c03a809e92ef44840a385f3009202ec82981fd12ee47bca0391e30bda16f48fe87a52702028c8bf81bf235a0eec1c68cfd26b2157aa03c04927ed25de02480bb20a625dc9fcd1e327ef01e404e525f90ae478a4bbc1470be612d429685bd0bda2fca05dc07310de02ec03980a3013a00c40258049008e457c84c90090df64fdc4bb91ad04ee47f493c917e92ef071416b91f9218e44842bf897724be25429fbc07301760274025915f014647f493c917f04ee46b40e291f909a6229e94391e2817701cc05d886f90f6473a05dc0bb280a00c40258049008e457c84c90090df604660519387031606ec8d69121218e0d4c0f080fb0232091a41fc873114d02ee03991f927f242648fe927922fe21ec8e780430afe5014025804722be402437d80a30316) (ReplayFast.packedGroup 6 0x229e977935a913b04041a4461d82a610822cfc07d130515de2d288aa898b013c06a421388560ce4229828d11ea239c1e4839880231a5440d4009842600241f491e3002247f21f4c07f2285004638d8011289e3ec21bcc71b0e064f02138c27126f108be2c2939c84272d8c00480111f6208a48bf82790426457a114c07d0b3d084e0088fb104fa47f48c8815f8e0625a2004c0111f6200ec8bf8d3b001209e4a29805522bd00260088fb112d6473c01c8d3b20a6017c8f7809110a24964004815f038647e48909379240247f437f92c70f32229a0afd1fd007645fc0088fb120a6017c8f7896b239e00e4048884f01ee057c1328387001221449458d3b284e457c1fa86fb0696091a0afc00923de00447d8905300be25ac8e78039012221449458d3b0d8247f4a13915f048e0d2c1fa80111f6225ac8e7803923de414c02f8091007645fc8fe8713109e03dc1c3826105b20b7c9ee9190801347bc0088fb120a6017c4b591cf0072024442780f7007645fc1148009070e098416c82df042500262bb815f00121314907869d0989002669d815f235a062c0db912123f200248f780111f62414c02f896b239e00e40488853113a214492c93792402517c4a88d3b01fe31f41bc83e90c160f3c1174009a3de00447d8905300be25ac8e780390122062c114884f01ee00ec8bf826100120b64109d1910c3a47f20afd1ad23de00447d8905300be25ac8e780390122213ca0480f7007645fc8638957071a084c8f1871302be46b401d917f218e0e340088fb1033215dc8299121041a30722bbd1ad00223ec401d917f0aee44840d3846512ce431c1c68b0c92cf11942bb846b098915de8d691ef00223ec4829805f12d6473c01c8091109e502407b803b22fe15dc8638957071a084c8f1871302bf44840c581fd02be16e42634577831646b48f780111f62414c02f896b239e00e40488853113a214492c8d3b01fe06dc89091f926f24804a2f837918fa1aac1f48473045d0fa669d81df28b6050a114d1ad23de00447d8905300be25ac8e780390122214c44e8d3b08da44840d393e50896116422e83e903be08a411781fd218e13140db86ab23f1131669d80ff23de00447d8905300be25ac8e780390122213c96a803b22fe05fc0c180830b72478c38c84c487d300447d8846d23de414c02f896b239e00e4048885511de214492c8d3b007645fc4b3857724021bdc9bc895123f206dc86387bf07d115de2368d3b28ba0de48f780111f62414c02f896b239e00e4048885124b2517c4a892d70cca34ec63e8967034e214c44e928b1e663cdc65c824708560d349ec8229045e1a2c0fe90c701fe06dc0a191f9009e15dc80484f9053a256a9ecc29906f200447d8896b239e00e48f7905300be0244428925928be4b5c27a8d3b18fa516c05f814327b240221bcd45f23de00447d8905300be25ac8e780390122214494583791a754f960088fb1235a44840d3846d23de414c02f896b239e00e40488853113a214494592591a764f94a2c80ff0d3e08bc0ef8967036e47e49bc920128be31f4a2d814306f30d2c1bc545b80223ec44b591cf007247bc829805f0122214492c92d7251634ec02a804f22be402405f8cb8a8b300447d891ad2242069c5828d3b27ca00447d891ad23de414c02f896b239e00e4048885124b206dc8fc93792402517c4a8945b28b1517e4b591cf1a761beca2ed44122bd516e0088fb112d6473c01c91ef20a6017c048885124b24de4900928b1a76182c1e48baf06f3091c1bc915ea8b3182c2fc8bc102de300a9f2d121235a00ec8bf9053218e0eec106838d03fa2d1a4b3d1ef00223ec4829805f12d6473c01c809110a24a2c92c8d3b12ce01548af86fb12a24f941234967a3de00447d8905300be25ac8e780390122215447788512516496469d803b22fe259c1a583e9218e03fc06d90cd0aea457c4a883790dee48021f4c199071a0fa24b3d1ef00223ec4829805f12d6473c01c8091109e03dc42892591a7600ec8bf813f0fb215d4863896712a147be0088fb112d6473c8fe84df23de515e3cc873692d734ec4b591f90f5247f2a2ac37111760abaa29cd3b007645fc0088fb104f209fc8af91ad285647f24b5cd3b00ae25ac3fc9200a8a31b749c65099806a13844bb4d3ba13234ec8fe543d8e1e50f2a03c39924a7494c2e34d3b80223ec401a803b22fe414c02f871b2896457c13c94071a76478c38c93c323224e6c45a936b0122513e26c84d523de473ca26c7992695501e0088fb12896457c38d803520a6017c9e19191285a501aa25c7030e361cd2a16c2830df20d6404688a3048d509e02a942a807747f401d8736a19b1bec86653ef8d36483a63ec0111f6200e42ba85a527de254263bc7b10691235663b854118f9154e4a385c2874f014c25643218e1e0164259411d815a4aa201dc78d20a6512c8c8872723fa1e648f7803b0f0a09ba01dc03b235a4a44863942d00223ec402f8013010a478c26c852d06420a0c8af83a70e0650ac12c808f21320d2c1ba885110a603ec9008871126e04742a885750b0a13d425991ce864300447d884d9285a0c84048403b80223ec402f828708e200ec042808123c6431c26c852d03320004190c853126e154c3569120807700447d882870e4e3cd413782d9064223549b59427006200dc01d41538e8a)) (q (ReplayFast.packedGroup 6 0x1d4a5eecb4b17b21a4429e94e70cee332c0e98ba507b61a54a4b855717ae1ae4276862317ba11d44108be3089250c440987a31dc953ae3ed881aa9d304b42d754318892491c0fa8813016a2f6c3a39430a9cf19dc90e54d9825651ba665c2b71696536466554e58cea1d4aa6cc675117e51bc0e19474a8df112490150378892491c28d92ae9997520465ac2b7178d27e634986230d6d22fe5978217178d0ade5a582b713f222fca378ccb084610ec21e843717c240dc1e083ef17c62d8c5d28cb50f7a1af42ab8b7b176e2f5c11f8339248652ba65acba517c60f043128cb516f652eca6c54e38f7a1efc6fe503796960adc4fc8ccb28de2d8c21b8ba507be520c665843d086e1f4c5a588bf17c212145f18c8529c60ca45ec80f501c640da665c9f919964e2622f94d0a023238c46b4ccb917e40445f04cb5999632d2808c9f9056e2d2ca378f332966117c115869528e61204a71879d0d762f8c5ec80f50d7a19c464280e30c4606f43e993892021538e1948b90a8df2deca71946f17be0c1c5b194e5103e2f8aa72c43b0d06491c90180b51e66534c085812b176e1d1ca618ba4a9c708ac21d946ea9c30fbc242472b8e5609b2a6fc43d045553763e0835e9c07117c23e48bf93f22d2c15b8e03117d53163a394d2a72f116c19748bf903a51bc21d8b7b17c61a0ca62946f17be1a0c9cb812b174a042c92380b5087607d45ed8b6329ba22fc46d87bf239d53762158b63062e08fc15954db8a922f62701c9f928e6380aa6ccbdb174a287c5eb5473887a19d4408947528e6535e21e8f32a9ab10ec79954d3887a204aa46c6770876480c22f8695291a1202a68c43707e21202a67c07d04d5533605f82aea4db133c93683b6a09b430c0fe904ca9071894a4154cb8c4a1af2a64c8db06b9515622f8480a39f10ac11f83df06c13816384825698db115c34884ed01c6473a50fc43123fa1f044478991295d27e650f82b7169638144fc821d18d9333e1bb87d0999b0a34a2a4c6d8876075c5ef86772012480c027845f0d2a1d4c35c881b254e19642cb85cf0206288e3d9857293f327e44148c6c85370a6c1ad4a1f9696333470289f9042a288c50f92b5199d27ee21b848093f327e44fd92b5103a31c2702cb4b1c0a2d2ca648be10cee10ec115879d0ea553265ef821d162122ee1b888bb0555531ea5e82eaa98b1d1c3a6881317c5530e2158339078a08fc1ad94a9056553063848254999b333460a821918d9333610a821d199938165888215165d21b612f845503a623d443688e711963812a5fc83b11ca0e52a5ec89911990b9612f82e4a487490c1ae498fa95e263c0f554bb8aae19cc3a951e38ce2478aa5cc33907920d72a5bc8c3109207aaa5ac70d0e122052a59c45b0652120a496d4a906c119061af88d711be0dc449686410b1552c6146830d055d52be3a8866b101152b62248812a95711240fa54a991b622faa53c4ed0a0d52962b285f90b8d528e382809492ff212c4bf476584d24cc23adc7650eb61bb29f1c45927c50ade15b8b4aa9430cac115549f86561212a3fc675088e1a54232881310361d7ca3f43a3888e0e8aa4ec8470a6d526e327852699970ce466554998e0e12c2482c7dd1209525e4158be0a92b212c4a15493843e2f7aa03c851011d332e22a85f30c4618946658cc90d1e055c3ee8565280d52462768502a91f19dc4469203009e031c090802ea91b070c35c548b91ce2252a44c6230d79521e38584aea90b1c9c13654838d2a47ba15bc2b7178e085c10f8b2f17be111433b882b17c20d94a40c82117c551fe3918144a8fb1a5435b547b84f2459aa3cc6930d7151de4a1884b06c151d634a86b8a8cb223c4a14e05872a07f417248238d22038c10442b7856e10e44118e050cea204c4088f330ed25194a39c62308be1a5440d94678e464a22702c4390456519c701c81d17c5333e40e8cce904751bc22f94710872120c19588231c0620747024823a8ce208c5f1547188be10e4a368482a8df2f7c10c8b2ea8db491c34182c7102551ae21c832526f151a62b485e8872f097c1cb546786562f82a32c67510261dc4a2f54638d26188c35c546189da14da890c6d52241517e2ad86bc990b1eec3de8db691d3232c47442b7856e2c421d1c67506cb1da440942b78316321410e821504362cbc5ef8bc703ae19dc44686952406517c15b845f1036108424083a306ca0fd2a2fc18b190a086c1158bc6a8bb49f429b4d039696086c5884c85887211146428d030442085c6104d0398b60854681545b8d2e4852a2cc33904be21b446582e6a8a71ca426351cfa39e14daa27c11103cd50269df81e6a7cb106c16753dd88fa105c167538d88be1a5440d937f0e464e329ecc13724054e7649e8586a6f3116c241532f8b2a1962908c6772729481e2d792018c9a1ae21a7c14f07310ac61a782b0a3c71a4c8f151fd8856199405f91f9822e07aa8f7c6710d71478e30f86b8a39f49f410451ad9256222a8c8c7290e2945fe3868254a2bf13cc32c498d931a24ac28351218dc61dca863c45907d6481a829c0bf0ea23fc2129c05504a5402633b924e9f6319dc98f4f3781064a02799c45907de120269dc6fb26b531f60d9932e983b2c5458480e31605260e02f808c92d7068c92f88a3914600024b3c07b2421243e38c826291571f543e7833f121d) (q (ReplayFast.packedGroup 6 0x2144427885524b221c407b88ef045e3cc4006885b1e36003c770872104aa545c9d7834b1e020e1c0d1937a801f07740ec871901be4e4a006c703001a019403180611e363b8474e871f253a21dc12a8f011e560d2c0d1800e8003000464d80911e563a7403288771e3509061418d3b11524dac79692871e36019426a8090811b00c402c804d00ae29cc7688e351d060a0c12080011e563cb40188c9b1d3a21dc78d8065011a067475c4c9b80c2063c0464001834a00044c184db1cde3c6ca108f2c84830a0c428928b1972090437786f906963cb47988ce91e56326ca0a8f1a99d3104c2d084ab255e1f4a64dc4db1a4529ee3cc855a8183029c06240b98172104c20f82d3147a29ec06082a50cae192c64d84990a0214a40ec8ce903ae327420984191c42085c2418d649937104c20f82d3147a02e453d80c1054a075c71580571c3a27647104a93a8ae38ca53dc0c1054a075c026804914f639e44ec8eaa94f7192c32b804d0a520a9453d40c19c320134025804914e6393438d93651c7638f472384130c96107432a8e51070616d454940b9817203048a18e48818302e451e8e4d0e36326c06084d509b2391ca268e4a818300c472680650122214492c928b1c8a38f437a80c09c8b00c40ed81dd252a01547238e3b045e4d947284c9b9c9a28f400c801b0826107c169827d05060a1c71f8e3d1c8a09bc3819520818329cc65c8e3c817328f405c8a3f018204369248e6c8183019424582a50062029c64d8f0d00b2015c7678e8104620a0c12288a1114a22a4418885f26d60304086808c993713549324a3fa2863c5a05cc2a5147a00c4209841f05a6195c0eb864b083a546411e82310dea0a0c9ad88a111524dac7908e690a4e28fc2458065114e023426a84d91e0e3c9c02b83831cfe0d6464d8d57017204344184a3f8cae192c29382830dea4d6c454936b114a217c4508231054a00c4209841f05a63c4c046803103ae2df459289ad09fe28fc05c80571062043473f4f138016017c06284ff1e2939a6a8c82830dea4d6c454936b147a00c40ee81d9250e3c4c453944500ca018c73495231db53c4e3cc84131e421c6c152841f05a63c7426a87990e364f049a58f12a7831e643258413102a1e444038d769e3b192c209881505061bd49ad88a9251e0a94018841f05a63c7432b864b269614a47818501094a35be3dd8d6e9e430a0c37a935b114a234c4b88f210dfe1c6c152872f0f1a1d5c41083229e4300c49e0805709fe13d414186f526b622a49b592a30b4254b473f8f21034a00044c184db1e2b39ac1f48f14aa5b1c6ca2653c18dfe1c6c9e08a3eaa574b5ca94d2ed0121549e2c28d6caa4b07740ec9523860603e2a8cc2a528965462a90c6e30f0149962809264aa33515c209841f05a6195c3258527000613fc5be4d5b883a19542658d5a9c8b107432a8e3d1c9a3914381872109965462a8dc1e11d6d54663768d5baa2e1eda549c58506b2356a468d28b11a129ee2808b7c94ef0ea49af415d80c2063c0ae4a7394e654647274a7385420a947684a6b83ba076407c4a3d8826107c169865703b6192c0ee8a3d1de239045398a6b0a4e14a4248802f0dc21b649e08eee94d73b1415381db03ba29ac2808ee7092200bc36c84ae94e73904778865703b6192c0ee8235252a00bc2948ee70a02273a536c1db03ba29ca51ed51b0826107c1698a6d03b6077451e82a3054a38f411a802f054a07740ed82a31c7a4a5432586570a5238fc20f841924920c1471c8a7705be1d445434a779c7e107c20984190c960c1471c82df10262a4a539c257046a1b5c0174a3d8826107c1698a6d2a36548432586570a52492451e4a6b83b607745398a75005d28fe51f84ff09f6391a51fce4b0a023c1a51ec41f03b610640ee81d9060a29ac51f802f14ee28f4a918a72947f076453d8a75147e548e0718e650a0238e2a90c413083e0b4c0ed81dd092226ac017551faa3e09d41418e24aa3f3b0413e8e22aa3b3b3c13a8edeaa37076c0ee8e4f2a3600bc11a8ed10542104c20f82d31355546e209841f05a629b47708e4f03ba076424884931e223c6c01f871900e2547476882a10df609d465c951b1141547636b8256aa3703dc9cd939384c64e4c7374a6d83b6077411b802f0dae29b4727951b04ae3b42a8dc2a1135d29b653682a3135d29b636b8a6d054a26ba536c2571c7929ae0ed81dd14da29ac0175519854638f2101c14d04054afe33d8443257d545e1ba8254aa2b02fc0f455138a82197c05f81e9235a540aa88c7070e0a16b2a87c7430cb1543633e80b10cb1542e331944eaa13491c027946eaa0f08941138b0082f305cc0bc802eaa0b124424a8520aa07197ca5355018ec21d6437654ff8f8a1f24376417b88c61a6c0bd8210a9fb1b7436887d4a9f71a6c0b4820ea9f314cca7bc84712950ace34d816904210ab615983ff055953a631094e8a9eb2cb410c8b48a9e746f47d084d523a1340e3ca8094996b134426f8f86856f32d415b8d02a95f1cfc27954938b9e19624c6c5650bf6162a45fc66b131a52ba15bc2b7169622fca498bc6a8df1a0ca375431884e0c2ca1854f18d06112440854ad8d0652b2a6cc68329b153be34c881aa9db04b49855497861250c614682ae917f0adc45f8bc69dcb159447c4bdd8cee1aea45fcb4b056e22fc5ee8ccb8cee) (ReplayFast.packedGroup 6 0x289e76090231cb21c6429680a705be4ea2396c419083e0c140ed81dd009a00bc4d8841313560c2c11589be8dcf076c0ee84d113fa013409c802f0dce4f2c39649fd9d92399476c82a10a5a0b7c6a948ef89a23c3241acbd7165e02fc5bd472d8826107426b94991d9e3ca42d085a305423cbc740838306b229ba254d2490826107c24f82cd0002195c32584910a46046c2658419060a12a439685d50f01127e08d80df0996000432b841f03b6106432581dd046a4a540258523027200bc24f9249060a12a439693d10f261e0676f82df1cd91cb65438a8909fa14b473244a99c7e38e429682df1511127e24980df0826075c20c81d91c923c0c27e8a2714923ac40f08215042e39f44fe8ab5037e11f218ec1db03ba295c52c802e8463012c536411ba4923b7472580df0996107c0ed8413083207741828e6b05be26cc4d8802f00960b346918002821b13d42ea40df89961e0406f800b0cae076c0eb864b03ba07647268e331e463c5c01984d90916019408d810d05423b3c11a92950a463c346638ac5158e02dc01780551d02043c4288091011e09f4143818b031e3b7c53b8efe821f496441b810f093d04367268e331e463c5c08d806509b200cc32b81db03ae192c0ee810d1d9e08d494a85231e1a331c6b48ac7005e01541258e811b66044408b808f25da127a086c11b00ca136401982830122214442e80c10219046e03284d90066076c0ee81d909fa3c3494a8ecf05060a8404888a710a61b0446992e90a5a150c18e8e6c81bf132c3c092871c663c8c72681dd03b6124c06f8237005e00c432b81d70c96046c2918f0d09fa08c476780551d02546c598423189be20d4477411b80021cf49438e4d03ba076c24980df046e00bc39684cb083e104c3258707252a4c041668ecf04620a8408d877b028a124c20e86550f6e4adc255411b80ae3a047198e4d0062075c27a84a907d239b45c08b25135a017c05380c1021e046a41ad24d2839037e94387810996107c0ed841303ba39347198f231dbe09f406f8f0d252a0b3476782a116b5037e031827d006613f426f809110a2213c92c80f725ae1b0406f8263106a39b26abcecf1a470a845b94ce9850e3bfa53bca771d35328677c84d51ded30e661c8c9d16f20c345e94c9d86160c4c5c34c3996e630e45ce4c3b90522e7261cc319171d29ae37e81f70eed246696280c48f0300043ca93bd0f0123be1418d3a8f03000448c8781099639347198f0d006629ac4778ecf1a761bec454936b147e229ca2280631cda549476f4a3f89aa28fa477ce3314d61e5438488ef18721c4c392872725fe3b7c048884f249230ea61cc73d0f2a1c2461c8774987703dc06f8e6c987308d4209864b14da095400d94ff102129ae39e827d05060a1c76f8ecf1dfe08dc393870914da356c00d86ec9233000420f8413059a24643ca870911de28f60ec89d9856e3ada48cc71b00021e54209841f059a1c2439848ef83ba076c94a914311464b1c71948a3914613549638f1691474b1c7864871817e2dca3c0c7070f0121562d084aa906b0b6453547818a2a340a2f5c73d2601132e0058eee84a31c1c122c515095d06ae13f81ab012504e60ed81dd27e502e63cf873680b71bf43cf872e80174f34000ca3d0002002c7738059009a3b14713805b04f23bbca058ed480b7104c20f82d3147a00047788e4100163b9c02d8eef00b23b147788e41048a22a49b588a101ee015c73b804d1c4e00c40ec81390172513477487210e3a019476a8ef525b220d404b83871d223b8c0de935e827339047788ec5054e39dc209841f05a6195c325841d0a4e3bac95184ff0b423bcc1c183591aad02e643b8c9b1d21016e0268e271dda016c26d813880b7013471380571cee3bb40d280591d8a0a9c0eb86510caa02e4142827900b63bbc7718ed509964a443908ef50bd63a449d785bf194230ec6b8811707da357205cc8a30489016e0268e2700b23b1402b864b0caa16c4691827910e1002e0008e411de228f4209841f05a6195c32584990de61404294805b054e3b1402a8e770096389c24c803103ae192c32a80b904a24b5c485891110be216412a870d1de616d42c28dbb19a20444005425189aa04e642a8eee8173012c71382510172135477793ed1dd102e602a8e770096389c01892d71216244442f88590272002e047800b0172030a09cc0551cee012c713819d1d45016e3258657093214a40008e411de2140451e8413083e0b4c02d804b00aa389c09c87811dc6349413f88719dde246476a4781827209063869516827339dc24c864b0caa3bcc2da952680b7192c32b84990a5200047208ef10a0228f40188413083e0b4c76282411c4e016c438878102720ddc6b688151ade3bca438ce271d8a140477182851a4921569438ee88f03140437987810316070c0da8eed1d22138403093d725ad1e0628086f303ae30e409f8575094a24444218245011635a2120c1d7193a012473b80b983c23a8a000ca3d0826107c16980b91c9e000471a804b14e60902362c4fd16f909060248e8303ae276475c408d83b20032007c18d0d89003615b8eb8800302e4209841f05a628f40468f11003600640188e4f04823b4402a8f2d1e220904768800d000213549438f1a801b1c0c13e82871dc23c04390826f1ab61e02000cf1104823b443818e830002))))) (q (q (q (ReplayFast.packedGroup 6 0x16843ea43a989aa00320dac6570c96503c00087a510f614a42ad403b807606d4a088f2c81f3502c796403b81f200ec727853d083e104c1d4452783b6077411b8085005d06d629e864b0cae148401d8e4f03ae07740da804701a506d671a8f2d036a17c478041b58a4e39bc78881b51e36134403580f91da21bec29e864b0cae148401d8e4f03ae0774142896b0bb23a0c14c804f01b117c675c85271cde06d478d852d0ca214f407c8ed10c961aec3568d47149209e49488ee0836b14f432586570a423c442938e6f01f23b4401d8e4f036a4c6c14c80471c6a137c02f85d904f23b846168f2c8bb31bec02292ef1971149e2938ef103b20bec07a452781f200ec727853d083e104c18383a9859e06d632b81d70c96077406b80d100a614820a8c05103ae077416080d081f3023407c8e3509b23c6c42d8f2c81f303e401d8e4f00a2104c20e80791e36134426b8f2d1e223cac38187a9270609649c3837e81f300ec7278051046a076c0ee9295005e124c78884d11e35039e0fe8eb881770bd407c403b811a00ec71a80b50175025e13c8090807700ec5138e6e807700ec71a80970a5a451c78d40978a7a195c32580b50a4e107c20981d7012e3c44509922305a9025e27e8be4807714f432b864b016a149c20f841303ae025c01d800b05a6021451d8f1a807700ec78080970066029c05a80bb05ee017c4c4858301023c6c74e848b0a5a06640478851109e4b5443280e68077025c01980a7016a0bdc01d858309163c6a0a4c081075209aa01dc05f01ba194432a81d901761c9c17b929d0b060eac74e85f11e3600ec29689590b82247468a8ae110b221040a4808e812f3b840a880b5012e02ee29e86570c96149c26c84df1e363cb47888701095e004c000879b0ba1025e053805f1dc2025c74e8033288a2144427925925aa039499982df1e363bc40198f2d0e4a1e6c9a587311e221bbc99e40979dc2017c36580bb288a213c96a93331e3606d407b8265070e025a0dac717106102ee26c84e31e363cb443b8f2a812f214c49b884f25aa1aa402f853d03b6075c328864b03b24ccc78d8083031205fc2ec85e51e56002404b8f01036a3ae435b8e830176078464c46a990d614f4328864b03b214b40718f1b01061c9493785d91e563ae435b86a916a921ae053805f10d603a42968f1b0106450a435c05f10d622d413187190e2e3c6c418c4cf1e691b2e77081519e5a09f413c8ef102be3b42072c23310ca03dc131826101ca1b2c0a8883094db188c2634a59827249ea524c1d91d723c6c74e81fd0a5a345a51dc52d142527f69b192d681f307740ec807d01f109160eb81d913fa075c0ec824494672d5410a8b38944f01cc9244a1d801e01e405181c5023528560718b328b0702142c14a1396662dfc05f8be4941f07f42968b4e93fb27f4590821f167127f6112821716a927c676f827d1ddd1e4620984190f222db4241882d16c11e46328864b0d751cb60718b7e8d8b002c0098e270d8a386c03e8e330826107c39682d30f2238d470c88b1854a2d6a3c8c8612a3d1cb69e68e328d8b002c3628e2d0106387c71380851c4a0b7c20c80dd083e0c1439644f989f223e2362ca9300161b140408e1f03b238bc2968b4f03fa3882396c1d91c4207f45a146c58d8a38c425a80dd1c4e002c20f84191c4a0c1404382df1c32075c0ec8e21164e2d0c0f082151c3a06dc58446c581ba3864713800b0026107c0eb84191c421cb40408e25060a0b7c3628b272a3e09ec0f08e331c5250ac70e472d8be612d4328865503b2387c2f481fd0b7a2d4a362c0dd0016097420c841f060a389c16f87191c32029c02e939b116222d4296891b1c5e1b149c58e371c661c8c3cc93d11b321e4471a46c589a638cca968e2a8997075c0ec899f134a085c4e1431d808a1bec3628d3a848b53d45e8411b9e1a27c478b40df8dae1b64017400f8e0e0134122400b801e002c72684cb083e104c11a8019046e0b34767951d05420c72007c00b1c9a046c06f84cb0002107c0ed841303ae07743ca92491cda1cb475b89fd141e0b34767800f05423a045098049005d283e20f81db03ae10640ee87090096096409c802f14660c4418d8a15143a0c1486393ae801f547476787270502003c77f929d1d3527f63ca81db082610640ee81e11d02012401789e701320c6c0df847d138527c62698f288e5b002c72680df0236492473680010f2a107c0ed841903ba076475b872d03c23a040248139005e4f4451d830503fa08549d78e9b13e205bc63e472d8016393406f84cb083e076c20981d703ba283c017804b059a3b3c1508c8e8dcf0784740411b8002046c9e68f228d8b493496b411b8002046c32b864b01be08dc3738523279a08a426586c5083e076c20981dd1e1a13f43968493005e012c1668ecf05422df2396ce6d1e2e14b45f246c580024f3472644a99d3e0a04752411ba492107c265800108320c1408d8781093f1cf49e7411b899612a420c841f060a046c209849f059a355c32b86510c9619545ae92870d891b9e0ed81dd0922013401746c59db609d476544a98832107c182849f099638fc71c8e3d04ea0b7c5ae411b8236132c20f841924920c142548e3f1c7214b497944a98832107c92483050cae12a4209849f059a046c06f84cb0002192c373872d0a4627f451382a10d89) (ReplayFast.packedGroup 6 0x1e042968b94827307640058627027227622c0c013008e002a254c22f06b2160220ec41d277a000223ec0450df632e220ec79300010f2e0eb81dd01a21dac069408580024f34042423180464c320fbc225043e303a0d2c2191825047e37d896a82371bec92f40e981d22c2c0898b2881d3045c08a8b0081cf004c9434085947a021400086271e1a137c791847d12b1037e29692e8818b4964a1d80d8810b0004005808500263c5c062808716c5031606284d91e45031626a82511e19021620c800b00fe107c0428305010e000439e87250f161e543c840878002021c9e680e913e2046c05d800b010a4f34074811b0e1202ec005801304ae0a6406f825906ea0dcc4f8807d010201747408e4d1d3639b401a818f01ce029c78b87090826192c2968f230e7a1e54408877309ea145406288a310ba501a08dceef05063b3a074d3cd0dcd039e39e93cd083a19544f8872701be4a7407382831e2e39b474d8ecf0916019438480bb0016393401180130066029c980825904ae0dcc1ba82991d021edc07d83ab05b203a4433936110ba20dc48b80c10d9a1aa427a92231e19039e9e68eee81bf33a477740bb80a2046a043c00127d2000405d80df01ce07dc38480870586015402895170062016412a834b1c663ca47408e4d1e5e3c340d2857f0dee426448688732a36047a0fbc0df095203e63cb88ee81cf02ec79487fd1dfd02ee06f86570c9608c405d80e70e12021c161805100b2148c0fb80f9079638ca07cc0e7010e004c4c440e781be02ec43580f901be02ec435895f01cd21ae4358e231c4a09dc71440bb8462037c48e93e90175247632b84130c961c2404382c300a2545c02c852310221e5c3bc40bb895202ec4c484a9010a02040ec8e6d1e2e3c8c75b8a0f1d3523ce37e81f78f4207dc47944a9895238ca477c72705ee4f421e5c3cb1dfd08c611885a71d6d21ae435828504fe3b02435ced704f23b1a254cedf04f23b3a118c231095221ac373c0df1c6512a611881d9056e1e8c04584a904a2016437344a983b20adc4358f0d24ea3b7c13c8ecf010e11f60098a3e8463076415b87a3046211f4254808b0dce169c42acf1709aa3c32373c4130c96107412885150e0e215402b84ab0e6e15841c1862510222c2c58f87bd1e5d12a606f84a888fb1e8c06f8709010e0b0c02c805500a2095419a847d0953169c719447d83ae022c65085a707e239343738b0084631e8c2098419078208c4161848106690f2e13f8ede84631e8c06f873701cf38cc1428ece81bf037c9b680e6827323bc79140e781ce037c48e93e9142503e64af8efe81cf03e49e68efe81bf12a407c841f0832076406f80e700e601dc18281391d263b8c7318ed703fa0b7c5a1413981ce03e420e841901be01dc1da80730952104c23e8a1d027207640fe8b4907962d1a09cce5d04f6398208dc7090596095a073d40f0015037e25481db03ba01d400580470462037c0738237005e124c96881bb0235037e03a800b008e037c09c873492bf1c844af44a99d6e2604750872112be2604750807701f23a8c00582310951260607c8ea504f609dc4c04a1d9d1e09ec13b8e91123a3a32509cecf04ee3b7a4c0ce9f123a3a8a4acc51b263503e607c914312b1046e0ec809d056e013408d495981f2256404e804727d2002a4acc0a31d6e07140ec82b70236003c78b8f2909ae3c8a07cc0a3037207140ec8079279a3adc15b8a1d01f23a5c74c84d71d2903e60398079279a287407c4231859608c2477c8ef1e2d2476025808691e71e8437e877690d71e849884853a59e2c0241fc1d903ae4c4a06fc1db03ba037a293c4130c961de43bb8705102103e60ec8f231d6e39b45078f1681cf5474777408d8e461e2a043c2c31c0900ee97688f2801b1c34a1f400180763c940008013001a3c4404680f91dc2021c737807f00e601ec78d8e351d3a136c7968f2b286a1c043d493831c9e12c47418f3101ce00cc2ba80fb031e3b4413c81518df20d6441f408781f23b84046800d1e220004009803b1e4a107c2098419083a03740438e9d00ea020c71a8f1b09b63cb479594350f524e0c7418f3101ce3b4416a838306b2169c778830505be29cc6a740e7a86a107c20981190b4e0b4a043c0871c6a051c07c8ee1001a3c4401d8f2503ae106420e81d90752028c7278eb903fa2c840f08e83037e3c041da838d168d021e07c8147000203740448087001a3c4401d8f2501ce3cb438f8c3081cf037407c8ee1083e10640ec8ef1060a09f416f80e719b903e600680f91e2100360ec800d02a238d426a803909c23cb478d8f2b10b6000401180130a4e3b8476882790002020c74e80230026149c7708ecd1d72002438bc7171301210613e82df03320e344c192f904c11cce381873282a31264000801300763c9432b841f0826192c039807700f201d47378ee11e363a742698f2d1e56210443081510a520b4c3d2855a82a33ae40ec8151270e3bc4780827b2599210674e8eb903fa3b8420c841d03b23b449c38f01076a20c613b838d19bd00060008f2c8d972ca45ba80bf174d1ade38588548753014c28b931a836b107c20981d703ba034c06b8051059d000601d8f25036a38d49438f1b0d6e00041d48f110e021c6c39943a983b20ea235bc03b1e4a06d471a9287286a3c440ec83a91e351aa626a93088be3)) (q (ReplayFast.packedGroup 6 0x3fa61e383989e6b1d7c73f4e138f7e384a792c45f1e4938763038e1c9e63492c52c4ef38ed23bcc40743b7868e0eda796c33906b93cae01280d29e2f1ec478b46c5888e1b12793d2311e213bd608b8ef49e4b10e42414e938be63a4a791c76710193c860a681ac9e3b532447a42fb85f64e9278dc1171c6f1efc1af496ba96238dc4b54f178cf61f5275cc43d090138d675c888882a70c040a944058806051c71a82ea85db1c0c12c42e985da10141744f15850a40a2789c11729b93c462168669022e079a63ec45518f93c1e36887d09e07222446d835a9e03007c09d4eff82ae1a3c1cc948b04093be6194930e9def007414b4ef5a4960d7a4c8c66f086a26443664ef385a60b3c778c05119f93bbe2218e8f09013bb600390dc9dd7116c19492629dd3110c7254ca18f0e3282773c01302793b8e00e801301a93b86014801b01a13b7e22187cb0cf6205276ed3a508ce0bec2414dcf8cf214a432985b48dcf1b9c6e74edb886e31661f584808dcf31643734dcf98b2373a76cc43727653b5e22d94d09dab076400240b3852a03240594ed1889a11da767c7030dfe0e02371c6e30db61fb270bd183225e0a9c7f44177a9160e520b8c17702e200ba393c727275d345e70b8d169d9b19e49494ecb802603ca764c45f0bc5054e05781529d8f1a0c0eb94ad0e7a39fa762c67f255e1d7473f434f8fba0d3a760c8951d7322040d64d71944e11040eb868127e225543be8d71158d37ce1bd870d06fd345e68b8df29d6310cc1578eaba6822022647c33f191d39ae34785fb1cd5102e44c840a9d4301ec0bf4e9d851a0aa274dc68d24c2251429b863d0b8d3a6627d8a3e9d2f1f742b285f902ae171a74ace370551264644789909d27051c0d64e918fba1594433c68f10cd1d9633487649d1f51bc1bb94f09cb325cc0238e589d1b1a0ca37837710293a0e89a947b1f013a0633484290ecb044c0f3416b82d61d9273fd3a70d3a1c8c7274e7d8ed24f7273cc43f0f921dbc4074e77882a1202737c28704fa45aa736c435243d39ae2b28866932326444044e69842201ec9074e65887e04cc06581f0813302644b9804903e1398e38e87ed0daa1cc21a0c3410841319647188848dcf0f54632424d849a1b9a730c93b10fd397603b93ae9cb300740694df188d237c2711c5fb244d1d5e0a583988e57051c10842738e5609cc13580810bd91d562358e228d871d5c36187549ca305a40e54df18f121e1c6f84e179042385a727d22d0289385e4158e169c971d9c9574e49837a0842702c23b1c09391e322949a9b330a4c210416582ca453a067c0cf1b31391623580dd274114ce25b85329c8318842b4934e9c33076c1a0922081db03b470c4e3b8bb618a271cd4311c6f23044454e3581ba4dc2718d20f0152354a717c08104dd38b634e92149c5702bc6a94e298f9e0dfa092c125026600ba62cc3e5079e3162713c179042138962788d529c4709ac03e93a09c3f1b449ed4e1d829e06b270dc41b08220df270cc0eb005d1ede108922f03090d0e1a187b69c0b0d040174df1887e488491c83430dd936ce9558457298d366634081f899331f9c64c4d71824a00ba262d203098a4c7a6b7c05110c135b603e93ae9ad34c7c901804f264d357612f90129ab70d0c2104d578daa1b443f64c3198620e0a6a9c211241e01ec0794363a41611da037c43f06c601ba259c0530965353e01281849a8f1ecc3764d238a36157268bc81d1be133a6147843f010a4894166440988120b9a66fc0af052d337604693a6998f0d8c2104ca18f121bb264dc36305a932663f086ec991f118c2104a278882289a63ec1570d1e081263bc6530a4130c620d82d4985b1d447ea4c0f855e141c47fc8ff11852b86095844103f12b1e2209202914f0a0c4534ac5808250b24c4c97d1311260633f89809083018c4204ab583ae5432549c4312a2506ae03181aa8efb00543be47818d0e1e02544c56929d12a1e2a0950294ef088ca8542038d1e080a01ac035193529ce223946c94b310b4a274977807a507241cc0451071200e021897683ab04149da406980d24e6a07ec1d501f91eae40187aa949310c44b546cd886a1b32122c69f048928fe0229422921f01c44874a3d887a515251dc4e1277508be021822e944f19f49ec4a1d8cea51d2509c4931d99283e22e923292ab075c4aa436d887607d2080c36d0201046602c811893e310f4a0c49d980b24af2251c45f0946206a4c4c69d274e48549bf49818a2a142497a881292fb1174159496b8cda54524acc66d1a6a545248ec697122f189435c490da63e542406a48ef8cce044c21a81e6830f1a540c348a38ce6155c35a4873888a523a433d2b304091e46347814d04091e062fa92268ee313b433286428dcf10fc9f2837c8d9b19bc0f446c58ee24aba1cec6911036112ca2e820687370e74201839a8d531a342b294f90b8904060808c768caf496494590cc8b03011437d8950895301d407f81b3030910767a2902f04fa40b21e5c215043a2ce209cc01324f5039e37d804509510216042813900f2160452c4085810a000409c8e330d8a1bf438f80e707961cba09cc41d010a021c0008eef1c663c5c2c0813912b23adc0058e4d00ee01cc03a8edf1cda3a6c38c80a703fa25f209cc41d1e2e02147198eef0002107c20c8f23027201dc0398e6d060a) (q (ReplayFast.packedGroup 6 0x450c263801d00261a4c9548e4d2a32400427095171fed546635985d2aa2f12b425785a92a2b1c2c90655138aae035c3cc87952a1b2dec5eb90030ea22f8c4f88bc7062a2d8aa85d00309aa136c7fb90010d6e488c35990051fbe203440382a31711541e6a78d52828704f4a688142aa07540c606875117d9540e3a7874d17dd53e621d81f085c31144212833908ee0b8448054f5822638d43b254e988720cac24154dd84220ada778c69708ba08424a8c14b25760f1c76046f980721bcc4a8424980821be4124437586ea3bc2a64c43f244236643c5409f80ea012404f45518a5a1542a63c033298d025e01b8096a98f09f40484d6f858235ba983c719260d52c60228248a9534caca51c48508720cbaa4cc69328d150fea1f940e86fb10dc1be847ea91f31d461e80bf1831522e02493809dcf007c77354098cde10d4a0451c7a38e201c8e24d278e9e349aa3dc1e528db24d43575459887a203a713c45d1c4d4836338861f2419326e21f841b1935513e73693bf0409513621e8e4aa823198ca08944590522ceaa0ac71f098d5046331941528221d9c32d94d3105a2cb281ac0e328b936ce0718db283cf10b40f3407d80fa4a8278acf1520693a5e3478e968efb075c3be5437843651129a5c455269549b621d932a923b19c448e4a77885a29da20fc41f010a1d1c20982d2821f12240874f7788a65162072c045286d019e03380e492b310c44ac4e05810649b2092c441024a38141c14f719ee23dda126c6ff0499358e5248d62a88b11443c853d9a7b22d0aa1fc01d002603428b3c053095d12ce28f84b28c1318248b3543b8766179aa18d18509aa461aa16d19709aa46729f9d3f3231130c661884aca857502c7d353dda7ba16d21bec415081a0df2a11c5011fa15076081813c859f08d416754198d062052987c437261d02be0578420a82b19843318b3c87971a7c1e554118cc6197c598538b8446267a647c1d9191d459e9c58b109cdf39bc8b3540ba38613548eb42cf84720b3a30bc65f0cba375a304c6170c122c5aa03c65f0cba2f9a9fdd22309564a943858380a7e7469c1438fa6a7d734845e44f7f9efe12b2746c4431d194fa608981ac99a3198c32f865d19a130c602c8c3087970f2c581822316410f2e1e5821916014596218831512b144a622194ff10293dfe220813300a607c27bbd13322ca09e47bf4e6f9cde3de413d8f8a9ee344a47bb82751ee144a6141827d22514f963408520a7b74f6c5a053dda4460e029edcb2114922d321dac33f08ca0ed29eccb8d18fa2e62997c41526311676330865f17dd07de2ce932e834b07dc0d281f7183e088c64141f7844e07da0d2c21d03491c1e38384aa89671c1c25953d7882a10341c143b788ca1f841db4c798c3231e29e7cbcd0f762f529dcc079282d45ae448820498f317fc3058c78998f012ca02436f86de331a89dc33f277144ae6ab925c9ee73dcc8958277050a3de2895d16b04f23e2a7b9d13b225609fc7b953cba2ae3e9c13c9174a783541c5968223161d4ef638587ce986310fc029805718614ea69d48b48a2cf459c7c0827f2301379e2ff860b1bcd4eee36e8572a76b53d4112821f164134865c9830b16f92d765ae8d20a737482495d53638c162fea690cb8f26c64e6c69053af8dba1b443e753a996820c2c5a153978c324e5a1cbc453072d4e6e1848b60a6f74dec10e822716914e5e3058c60a6f72c0c10f8b0e9c530dfc3d68df31c512d769bd8b73062a2d729c9c3cf16194e2e3068bdaa7071a1c2e1537f87aa2ed26a7c01d1a9d22fe3a88433117d4dee185830f16b54d8e1848b78a6c3007c009814285c3115c0e982e0a6971a3c0ab8208a6831ba436b87d49d8b11ac762496b817e1d3c4b5533da0220d7a97fc111029a181c22b92fea6673fbc0f0907885cf0c241735323a9e2528ca5642e7851a0b9a989c64b298a021a988c67b256e2042986c74f017e0ab21fec1ad10fa21fc471888707320ff43b250238f7e408a984c607029a4bfe7608790858b0b1490f42e1a412238c1b8820105c20e5297cd34504a607c21add4a906b5393e0eb8e4ea46310ec1154e4f8d06393a709c455246137163c487ec9b87370c7098dc49b871ef46e14a898cfa2a22967c43b28a942ce8d290b30b824662750c3af084103be0778ea08c3b00941a2861c9d8f11ac0eb844924723b1a1d7c3af259d0b169d3843b265611ac34e8211075a4e940eb92cf0842054c16293fb03e14bd612f82e985d223a41cd4cfd99fa0964384880e9d97005476540ef804a007c0774d47a45a351c32c52f3a64a206a78acf151e894bbe21c9454a5d309549694ec583b248e476252d1887a4b1c37f86fd101d4b3e08287b506913bfe22a8efea3f310b433491f88813097c1e98409072d4b369f588a0a49b1a04094924ca58b23a41744e278d36389a067c445019d4af6539921e9b9f45fca60934513b2094c6e74dc38f76370a959d39709014a768bf94c1101d4a5605a92469f9b3f349a290caa4cb0ce4811525f884a0d7a14ec29d06b5493606681f285b70b6c1ca4e258c9e3892924c115131948c644a88e70ead489e4499225851a10ac41d521f88764c8a3abc339078e1d5a8a7c42f101144d646c835ea19b00540128140a05f111c2105023885a3bd47884f3588d6076491c8f351025404e012801f01e5) (ReplayFast.packedGroup 6 0xa4a8287852a390d8e4e789d30a7e271a163c363286d095e12b802c84b31834a3d414389fa13ec7ea402d805a3f94016853d04b23efca72814284b300b44f3951713a5050e37286d70e8e1dcc33982c7010a3c02016d02704b200b42498ac10dbe1b5c56c8695092e1cbc0a186730d66149c8f44143803600a40688142892f19d467484131025124e12c86e50dae1dd40168ac10dbe33a4a72805b09963ada016c4970c5e096481386e50dae00b4a9d869513e251cc2498776805b3b8401693410dca1b5c3ba8695028619cc35985272221050e37286d70eea12542488a64805b1b9436b87751dc2117c016801b092a12440a1899913c21a5442a8a65a45a14a4293800090ab1b9436b87751dc219cc35985271ffe422c0f0899e8a4f29d457f8a810e9e2b7224bc85504b2409c7e284972626149c53289e08a4f409c24b867b29a61b9429386250927008c00d809b0926271a7e2c2590dca1b5c3ba942313c219c47808fc5000126663749525271626244cc5341a846278242ac6952a7518be12c90270dca1b5c24a849115b2550431793e52a921dd434c94f110aa18a49f893408c5f2b6421d845f04b2409c00d80292a8618bc06a81f103861202aa1cad903ae19f41b6922d0d3218b2aa0cad913c21574928851b295a508e414881f15fd096612c942308be1b9436f878b064a49a2a11c25915b22b0253ed4f110ab1694a37425990aa1b9436f878b0052006c069825914f933a633a8f0084b30a3c23486e50dae006c21c832505a60b343a3877308fe33a412c4ac19582278253ec9c31056279a42ac9e70d8a1b9436f878b28d629f22dad0f528464442249c6df0dae124c248867f245a1cbc42a8e32892f125424884970b2e07dc2da41e988620a940f4496b886225aa23fc43d08fd4b7e19292deaa4b267c10c89a49fcb3f944f04ac1905a2b02a54c66304dd3f9612b89e70a92274a4dec48505f652a212bc82d04ad09be111826e9123224495549b78ece52b24d4c69d08d624d63c28d5284af55044e1881f13da5494014801b289a034c4e7899f087a117c4d4931304ae498a137c6af126a29da12bc9a90dca1b7c36b8023003600a4195832904ae26bc4d9826f052e02fc2108fe504be26f419f89b7047e1e740014fe58f3a3f92448c8910d5d5506aa19540aa93075c340922caa8f119434e8211274e55161d68484aa87270ca26881f13d955064e7854113a554fe08881acaa7b4aac27680e30a825172a9dc9e11052279a532c82914c95496a929246a45319a43df9228921b1a0c22494ad1c962432a9cc4470ed2203a1b2c44706c924363b4890caa6f3c44a32858aa85b50b47c55535861654ce1468db2a94f150ca5355318cf654be3b494d2aa4f042c9ca5525803600a4a2680d52a471da4a565521889207e21bfc43706fd547e23582b28b6b19ec2da512d86720f243ee8efe9eeb44dc896827d1ee90dfe19f83eb06fd14864d289d3255626ca163c6e50dae125424885210a460b1c3ba547b8446044ca3d4ac190522b02a8ec0f32749546e62d82b6a637008c00d931b0015545e2a189cea8fb19d4a3e4ad983ae19dc7804a7d938620944f64a7594ea2b643a88a7c94eb1d2c3a68a74aa2716ec852550d84ea45d2a85c6930bd1409e81389c6a7df11749f752df88b64b7aa82c99f042e2692a50c697290f19dc35c46f58dea542aa18c2a308f950a63229202a04f006c011809d204d502e21c94a0a04f1244249902725ca1b5c36f8734a5cb502c26d84e12365409e36f86d725ca1cd481353818d321962972c6df0dae1cd47d35027892612447f7cf9b09a63e527f5c4371c053f164f389ed0e9a26ba7dfc6732a093ed623382109f0313fc87d4f018d2a48b2252c58509490e96391879727a10e7e1d2839e9c9b1b4436d87768b6f01dc2db4d6780c6531c976803e9ac310eca594c5b8d2e1ae262ad4311f010c7627e831c807f1bcc01f4a33a14a1a9c85145bb8b7642842df910a8b7716f42dd90aa8b6316bca4385b093fb19d4035427b837e028a01fc03f04f526362b29127131912a61c385b9095125ee02a942891a30f2c5198b1a8e774dec58d8bd104362d52378d3c116362f441108b3886fb4b94260435592f631541e78c5a860703fc0db818484f7140496b4243a76a2d545e882171671056e27d86f313fa1552035c43d102100c63c685570f3a1e543cc80d71c9a400c7f58f3f228e3fec1818fb500d63f7c1518b7b01ae400c7f58fdf05461bd40ad8fef08e20a0401888d11fee12bc256870b0ce24014406880706aa359c1be8d60806300c4813415b82b601347fb84d3270e40020adc15b27023f9a0adcfeb0e3209d403488af2516090c65c847d069601047fb8fbf10f606fc780406b9f6a3fac2ab878d0096488c7fb806b09a6400435883bd041e3f4c7e2847503fa2d249c3848480d7505c7f3804b1f6a01ac7f7815b26b20adc7e9406b85be1c64035847104f61cea181c7990aae035c7268f3f228e3fec3ce8795060601cc43d8ff720063fac37882a3198e3f7a378cfe700e21c646638fe700e63fac7ef809d04ea0054378847caa170a8c65c541780ee505a468c8d108f9409e65c88d191a20c8a181c0770b3e0c0c07a945b204d39362ab80d70f321e747f585570f2a1e6406b8e4d2a165432726c55701ae1e64a898ffb0e4a)))) (q (q (ReplayFast.packedGroup 6 0x3a462358ed49cfb111c73e48a7807a229a08fc285023d39465138f7e849b1bf4126475788aa1d5a65cc4471e6930b634c902710352bee34c8af7887a117c7804aa3944e0b1254fca41137d298e2238a62951f08e411d8a5d88be10824d0c4690841246601e8919197126564f18995105626fa4cac9e3132a20a44ee499594ba268421e8a8f13361b64a398fe508be265491f9239042a3ada547ca7f08be26fc41589e294df1d1ca564a6787860ce492f4a638ed20b3a530d44d087a1a0ca9784c48be30ddc1f945258cea1b6437587670aae48dc29285f11019297e3118e5094bb076495a4a5b85aa1e8c1664a57817e30b2520c82113d128e610b89a0946b1a544514a17a1923f1c1518fca94230c2c23b498583b22612506c1571d21281e33f8f2293eb052c4f7c61329e92616235923881b31a0ca90402988be006411c80210476009c014843d14fe1084042800b0e8e4abc06c40298db21bac01489ab130a10dc21d87d1003208d401389ef100e27a24f7c0d10055261611c823b15f61082211cfed03c241d2015c02b054e0a9489b402b9fc20a8c7f64029810a48e489e8f7d087610dc2118029136a1b6437587d1005626149168a6f0f7a27bc18b830915461e1454749ef8dc21b6411b82350e6a3a0a4c2c6d90dd61f4411b8235130a295c7ba8f7b22d209e47c149858db21bac3e8848507de0f045208a6714ba19bc19c8809130a262c47188db1e26297c4f78a39043244bc53191e314c127be37589888057284451a8a41141900a621d899b1efa1b6424286e1134e1cd411b8235005600a4741402b886e1b6437587d1005610ec00c813b046a27d452d8a6713de04443de906e93eb10dc36c86eb0fa200ac21d8019027608dc11a8a171eea281c08889f4948308dc11a8a4094c708dc11a8a9f15ee298c520c23f1ee9285e11a906c93eb10dc21d8a1713ea454c10a9547148144f600c802101393fc689e918305423fc27bed2d3134d0d8e1b18f7d04f24582969c6e10db208dc11a873525a528d63de8a3495f70064010802703ae03440054aa395461ef457d4af7953e1ef457b52b793d21ef44da52b588ba10f491c4f7b850609d47bd4f49833e3d22959cf6721aa09e486752658f720d7a7bcc68f029a3de206ac019004e0e8c72580d4a46f19d445185570ece526a917c67518b529fe0eb8449247129be53787bd14fd281e4fa87bd140d48b63de8a66a1930a9c15290c89fd30ce47f446df878649921a2c461051e075c2228421068a0d1c36f80c7019600ba2a7c54328c115162a294db17c115162a7854517ed486ea818b7d170e1d2c5c44c73963a152458a48d58d3e31cc46a8c7498e715242a68c72928325044755217969e15045a640d3803a004c069516b88ba1a5c7348ef1141e076421e89f124c612044898256a25f055c1e487dd08aa485a748c5f91d2144a6400866711ed18f6282863d0b1144962338fc4a13307f481d50358dfe4972803c43b0cee3ec48039202a04f1f943ef86eca00f3bc47118a0e950f224c4939295150d1b7e1478305246e1b7c1664fff8c260f94a7a4fe58d2a117c40d4fc58d2e48cc00d82109f7f19d435c4f7984361144760cec104093d7e22188109eaf1a5433a8f0199d2206a770d035255539ae33b94749cbb19a408b95368593053473542bb85760b242104e278072137c031952a9c4702a4027801a9be3483c6b8c40d263d34a633a86970892480c7d8950924660844054801a99d31c8c409873d0289328603f928099331cf439286ec990b159434385c4985f1a2c8b586ae985744ec3f649678e7e02b4279401b8036259a57fc01b1c4d049600d812495bb006c8944ad980364c420b8c01b02e1059600d81649583006c6504a81803635c2076c01b01d929d600d8df094cb006c64c45eb803617aa439c01b10e51d6e00d875a8947006c2514179803605e24f6c01b2a01279e00d94fe824f006c09349e1803651fa4ebc01b2629274e00d9300939f006c95b49c780364ad20a2c01b02891bb600d86ec805f006c01749c389be3a624d9d27b0db613ca01dc03b213126be90d8bc6934b0134256465781fe06cc0248656933f01dca0649998e4239724c7c97725da511a04bc063012d24a6a718c851b7123c6081922f10ab1034901477b8ad2187c2d641e5822607923bad31308411dce21a80bf131d1dae97e8002855b08fc15646e98dd242747af818f20b51ba682b8f4d031a3d5a372c6e5185e0f6c61546e587c20f9469446df80361c242f546d7802e4d721dbc01b076e3282317d0df1ece09f486a460d8b82440a293c93d1251148e95f86288a4310d40f544cb9c924caa23fc45f08fd125e22e94e8892b0fac51e449188621d9212bc1d5084100b695984848037095c4f08ad90035008e23182108037095c4f0801b005a155c7df876b092212543398ee10a45006e011801b139d008e016825713c2409c35986b10f3a4c6c916401b805a008ca05801a80530a0c13a8f788037095c4f0899f099619c424b86e50dae006c01480d90ef61b5c37487cf13da26bc4eb80bf0ea21eec80344cb84ae1d4c4f04497805a095c4f0802313e210f43cb822a8047008c4e1449391e2388a1b1d125225e09f47b64023805a008c014849306c61e1407993a5139e26cc4e98521134a13b444b80e30d225272249c02d0046) (ReplayFast.packedGroup 6 0x2401f829f0e923f64771928722161c64487930710660b8c2b288fd0f5501962b380fd0ee1018603490ff147e13d44e185d50011017e02090d700c601a487f805d04fe17ba02ec04121ae003c870806921fe135426f910b222a1c7c3d292130ff6448a020c05d0b4e01f40328f6b00d243fc020906700864384114902100be018448888591306023c14184d521a2216c8854061a1c2017403080b9001101860328f6b0452408402f807d0082419c390806921fe3af43799365224612941178ac50a0213548688fd922160144437405da22a019402e90f11ed60184870828700e10186020906700d243fc0328f6b222a137c02e90f1023e434403e804324f235bc8108fd900be029c27e808f10a2496442e92d701861b1c087405d80ca3dac94890ab00c201a487f84df00fa010483380430e42023c4289259045e017203ec0651ed6010483381a3031e43c494890aa80cb01a487f804120ce010c3908ebd113e43440c98fd904524084032807d26da438203ed0211fb2445403490ff09fa029c37d82a10182246442f8281121643c44bb938709ba4462032c05b00120a9c03490ff0a02010c060886311524d941249122808301042dc807d00ca3daa03ed457222a01a487f803909be01f4855806101224344a13944121e2448c0cc86f7011e214492c92d709f613f400480bb1fb1024603490ff28ae445426f808901220a0c87082f70b06442c4af80090f1e1542048d457222a01f4855806100d243fc37d84df007202442ec8851053249644e1810c80fb4a4487887211c5e0564a2b820a80cb267c2669119013e16ea020d457008101769b29122808301a487f8041284e434488a80c500fa4a842c1902100ba01dc885852d1ed613542608065122a0a0c92c90e1138608f2062c041018a16dc7b540c5a22a01a487f8041284e434437d8045252242ac3908ebd00c2137c131902124f235b417e90e1073e0a0c45380910bb23f6442882990152013c0f680c484c701a487f911509be4a4485580610df6011417b90e10506510c2ec885105320a8c92c810d8012043496b423d92be0022105d11500e301a487f84df16c50106390806921fe43c4a458f6b04524084038911509be01040ac8b62808301a487f84df00be00e42c18e2f221642ac2968199008101c6114902129163dac878872100b6002403885832216082c142828721a21ccc870420b8416169c8704071a1e20564038872100b6002410582f721c1082e03490ff09aa00e4a218851251650c41bc90d082b33af4142828721a2438402a886105da0bcc1b4922080cb40847b5806500d243fc01c91150a5a0df4048411b80ae12ba04bc09721a10396387897a81bf4e1c7b540af81e6082c0574071a4ea442a034d34d223d019e26c80de80830df4047403d8b4e445201bd3ed2215003e01b8f6b001e442c03c9287223d00de007910b006e019c87f911f0e3e01a42709119250a50848559021008200f47ec4069a23e019c87f86fb006e018c007910b114e3f6402094212041019e88f803700c609d4033806920420b7ca218851109e4a2c07b86f504c60024360862726b63f62034c00f07d2442a033c0672232138ca96911480cf003c88587010e3e00dc13a86c9250a419c855803510a24a2c2e886f50f260022020c00f221609d437d80410dea11f4004829900ce175488f406789ea146c713911480830b7c0318ebd114222a407b936b04c6510c88f871309c2137c88c91150f323df426385d32a3214642ac403d808a0b7c13a8d3b014e019c450400fa23e003c01e8f6b09b2135488a952d21fd00f6007911f0e3201c413a803d21fe011437d84d109a6445488c938721e20104457928b26b61bd423e941f1fb2002414c91230f3e146c72692128083098c034923b05b2408485580731ede0ef201ed11f0e02003c02684b10aea09d401e911509ae44641de938726e61ea485590f12246419c02080fb0322054201ed52d223d003e88f8307047a03947b5803d222a046c87f800f286a00241688a1716f5046e0728f6b096a09d40ac811b05ae43c212ec49f0011039601b911f0e3201c413a80970e362144427928b01ee1bd4131937d001100f688f827513264084039803d1fb2011c9b388a1120e039443d90fe807b09d438c8071063a0a8487f939909ea097401e88a1114a03dc4b888d3126e098c191855505b2127c00488270d8500f601e871b0dea50bc00491230f26484a12ed11f0e3609d418e90ff0e024e4208dc25d20ce046c2fe88a11152446496a928f260e16042dc8575037618aa12ec71900e2195c457891504ca12a4983415984ea05649c391190bda16ec69f4159a15609740ac90f08aa313ec7b582831d3243844859279126e154481046438cd613b43214f7d815a143495445a5a8de53c42d28a1c9ef7075c34c85690a3a2a227bac44928313cd625784b10a27144c2848f238b261962138c03909c209c273fc0170026061269bc81d1a6d26164c28e7e990b17d46424a0d88aa28320f2c66903c91dce33687729e27045c91444a58086129273ec063298d34a61958e7c94ff29fc6944e8184423a023bdc6710ef53b5637d94b092cf1bfc99b424986b20922288c51112cd1ede73487b68813114c204410f8086043a30ec1db0c3939fe0ec8e7e98631c1c618434f87aa0d3a70ec3d51c39)) (q (ReplayFast.packedGroup 6 0x110c3859325002108ee28a87068473075c4788658846f117c21e867f003108d611a8237182a045c6354237822204546644235995e31440898db6814b011c039931d014a25ca117c1bd075a0fd2105c7050e7e01f200cc0191e0107be00c8af683db006457d41ab803230b20cdc0191c4505e600c8c9882e300648134165803233a20afc0192249056e00c8fc482b300647ab415180320d120a2c019200d050e00c83b6824f006457f41258032049208fc01915b9043e00c8d46821b006456c40fd8032393a077c01902e103b600c816481cf006456040e180322a0206fc01901d9035600c8a6481a300643ad40c58032128a061c01902f1030600c89ec817700644f340b98032049a057c01913c1029600c8872812f00644ae40938032273a048c019138d023e00c814480fb0064376402f803200ba036c06d273d01669718810801b0164006402997922cc410b8b4c803300644ca807c803344f400c89a7046e08d40148e830dc21b6439a402980fa006453180190052269c4df8315135501f64d38019153e00a421c82cf0e8e021c547407183fa2c0a034c5970c55019e34b8bdc80cb19dc4fc40638ce218aa030d15922f209e47d5405d847e0d82027c4430fa9011610d92ba8083050c7e7403f817e38e4524403d8b6a050c7c04027887e44ea010c6971269006600c89e3004220744f44019804200f419589a71356006401389b5047e26d436c86eb046a1f4495b83df227d009e01e843728aa006601e832b0032009c01f80d1133626ac4d383291362008411b847908f6010411f89b507d626e412f8a8f010e0a9c71f404193d21b6437582352472021c74f8e3d100e07847698ccf1ce900fe01e843b03ae2a3a01ec9bf1482008601f89a7003208d40138995008226fc0108447088611244d580d1136a266c1eb823f21963f6c11280bf13ba14944e54021804200f491c4021807e269c11b8019004208d404e886a807b0114020803c808b112c02089bf132a269c18383a301aa392c19689ab1f620f8c4e58467133628e44ac4041932a00fc4d38237003208d401383291a5210f4a268a61136226ac06884811396266c22c80bf1372097c1e98fe2807f269c11c823b007e10f423c8774807f265401e83a30f0a0cb201ec9dd105a26fa01dd257287500de33f8814801f003c88f401ba8520842007c01b1ed6003c833827b2896434402090d721e209dc0079067006e006c7b5809f1a5e42aa007c04121ae512c868800f21c200dc03490ff007643c413b80e700ba448a01dc03b2232010486b944b21a2003c870806921fe011401b87370b4e1e343d0911500121a9c0ad403780363dac03490ff006e44642698857221500de01e90d10e0600dc01e90d10e0601a487f84d127f2445201ec03b21e2010486b806921fe003c870803f2216134401e403f80d243fc022804121ae09dc00d8f6b00f21c7c43b940d26ca42ac8339123032203ec2c281508077037c00dc04121ae01a487f801b09aa137c88591150b4e4384007885b21a1006e02090d700d243fc01f801b20ce013c8688703007609f44b490e0807701a487f804121ae00fc00d906700c600ec3798060809f018c37d82790075006e01f801b21e2010486b942721a2003c870879b00ba013c030d3cd0011017637f8968809f003c870827900d243fc37d85f300c600e475e91230afa28ec1388839120e24440c5819b05320a9c07b884321563f6412380ff009e0d2c09d8141065e07b40f782d905f20bc42d68261084215ac1c3889c807f010486b803f21a2003c9e190e0807f00fc855801b21e2010486b806300d243fc01c942720ce063c0af90e104fa024c4289259045e448c1ba93cd1fb2359c004403fa23200fc02e944b21a1017602090d710ee442c38c801b21e206f4031806921fe00e400786fb04f2438496c85a7070e44541fa898f00ce0d2c7ec9021048e02a403d92cc807f010486b88b526d6025c45a936b115e496402090d7223221dc8858719028e006c878806300d243fc75d8ebf284e419c11784a122461bcc1ba824100123f641618e7d21c1006e02090d700c601a487f80391d763afc13f805d21a200fc00d88af116a49649b5891b0356024c88c818b0346066483390ab01fe21dc2bb910b22464c1c95686f70d1a4b5c9e984ed0cca15e4249403f80ba434403490ff0072010486b84d509c2137c8859119222a1c7c43b94210e660184855401b8082435c13f806300d243fc01c95290036442c01f9425215500fe00d910b00ba434402090d704fe018c03490ff00720e3413082d9093e002401f8fd91ade5084030d0e11082408200dc04121ae09fc031806921fe00e4973801a80bf01ec05780ee8037010486b827f25b20e2448782d912ae01748689307255a0974346806300d243fc01c82331d763afc37986f925ae159433284ed0036254c42892550356171a00dc4ed0d1a42ac11a806921fe122475d8ebf0aca1274332895324aa171c401906700ca015441b80a501c2006c810405d8082435c13f806921fe00e475d8ebf0df6017402f8851109e496494580f725aa28fc2c0847d048e507c3328299069a0d44030911500e25084885890f25b24c1c956828d0716159434684ed12b501c689186ff053201a487f8a3f09ea160496a80f70082435c37d823309123aec75f90211a06) (q (ReplayFast.packedGroup 6 0xa7c1429385028e122c24793a70fb617244a5884707364e9406e848b091a1a1c113853b156d0a169c281470916123c9d387db0b92252c423894712764e9406e85750b720a1c244848d050a1a1c32e853b0b12161c085819d0f7228a431493a5270a01ec16294f901c20b8a142c287145e3b1c1428af885c702a403d837f1cfe049419089731f250a7e13a829f050e28bc32e868704ea282c244848f09164e9c3ed9383128e495449d89650b121abc08a8a19050a28dc2218ec5144a1504514429f853e0b8c4d1881f07351026235869d1c6253e21cdd3a70fb60a1c247848b091a2b9434685c31296211c722853a8647208455e42e385c6295217ec14727090b8e1438af90cba1224247848b274e1f6c9c189471296253c49d88cb11da16242c3810b022a1ee455382e3105a2b0a179c25f07350b8e22093a70fb6487c1bf8edd060e29a4558840915210a7e14f865d0d0e122424794f11d8e1ee42c3893b12c61abc52585490a82294c4db8a46853f0a1c7638a5084eb0a1c247848d03a61a3c0a68275053e251c4a792551276226c1718205080e254c32e89de85c70a1c244821d145e2be4a37810b29e21ee41324287896a0bf42ba82e3050e0c8c516852705e512a6244848f091a1392191c4a90646149425a4527a91a18aa254c28705fa17cc17985f71cd62882179c28705c639ac516428785fa0b8c1438acd0c1e0a1c29382fd0cd2122424782f30951149e25a82fd05c6044c08b8a0327122a72254c4a9050e0b8c191893115c6122c24685350d2203749d28a4e89530a1c17184b501222bd40e8832305fa123c245848d225224c42988ae2850f12a4293868f05fa19a40e884b50aea1224247848b01223f943ed85c304ba251c400893b050e28242c49389022e2a9a293c5f905f912a617e84a9148a17e429344a985fa0c8c25a85f70952149e25a8a0f01ba0bf42458323091a3bc40a386a90cd212242478fe50fb617244a3893b0b12044c08b89ff27122a62254cfe50fb61304525447d95d2513456843238a7a0c8c32d875286470b8c1918acd0a7a1af42f984b501223f943a98acf0fb619dc4008a2103a211f412e43238a7a1d4c33b8673064619d429e86bd0be612d425489d10d1a14fc56d8fe510021f6c12e44a985c62b5429f8ae286470744512853f09510bf619189c105fa19c434a86bb0d7217cc17189db0a7a14967f287db13a21306247848b091a1a3429894f70b850976247848b04b90bf60488fe50fb6149451582fd08be0744260938915362bc44008acb05c62bac247848b0fa6180c3de8527149a1a3c12e452785c62bac56586030d2a122c24e945b23b62aac72483c9233d13060488af10a4a1a54171862b0d7219cc40e84c08a4b0b8c28cc519291a18ac73545199cd619dc3a986b10cee4e5480481d71efa165a28ac2150f2113f622c8eda899b1eec3b9444b88b23162171c4cd0a2a19b422586230c3e17cc1918489091e27544cb84fd0226268c2c482151286223c47782e313d51456266844b0c46187c2f98489091e27344ea89970cd2044c2c48943111e13f44d1821511de12444f586c5135913f622584b51de213ee2ed8fe4899b13ec266853d0d263f744e644fb899a14f43498bdd099a288429f8a2889cb199428285270b111336266893f1246112c2f98489091613944e244cd933a112c30f89d5096a19dc9ca810b089617cc244848f0b12099433387b913fa27aa142c489091e0a12252c23b0d6e203224fd3850bb64e9a167c457059d112e3499487094a0c8c260844b143a2074561444b894a130404891e30d7a14f440e878d091612345748af1159e183c225849f123e12749308a550d2214c2260c4b50d7a27344f2899d281626b405f8030896b0c8c4e044a983a228a2252c69308f10be6247848b05f1128e3398c5a86eb1c2c4ba432386ea0c8c4e644a187c6081224fc4890916475c8d88701258d12761f493a4892740dca724375a9760dd223ec68d159111e633986b888971224245854709c910660ab8c7d07c74ac42e243d7898e4a043688013095d0ef6257877a87131e0c263434d8bd21ca41c2415f888a223406392030196057a191c32307120e8c33a834d077a26b405f80310ea50ef61a6899c876f1f6c0c3425d84ba154a1a6c82b13ca0e2c1c44323905613d41a68322873f498449c438b8cee1d4c3ca94ac871320844f5437d8da613ca1bcc67703ae1a4ca7894ad0eb21e0c06080bb2582144427990cd01b10dd641589e486d312ac383870b10190d86893858886a31a3c13a92b1286d0d362ad94e4859f038c16743458832104c0ac432d88d20562191c82115f90c7633b8445111a066c90143158f7e397217ec66f0cd22bc217cc25d128e1712179c93b0b110bb633a86ba85c702444e042d788920562167c48b091a1a4493f8206853f1a3c0e9848f091a17ec894829e826f2bbc09b8aa48543074c247848d0d1e181c47b829f928e09d2143c68f04ea253c44d94371276074c244848f04ba20042038af115861e442c482150216484451b42858f76199c2c3428388ca056213dd39d12a509d6247848b029a1712138c437260909962c686330b21098ea86915684c329646328fe884bb123424788f680830f3c1ea83c9189d00f601e8040849319ec0f640ef8d2e03bc108423d8cea08ec409880d081a) (ReplayFast.packedGroup 6 0x2bcca2687830efe2b541cf8ae30a82154c1024179850a1a2c41485ff072209743ed8179155e2aa43c28265150505e61b084c108be206c32294d30e7a01ac32882850bfe1a2c21e8275026e198c0e8817905420be40a382ff00b2274c07382cf07750bfe260841b077e0ee417f82cf87de0e6a0bcc3610982534c14285ff087a09d4245840702f201643d882cf028e0efc1dc82ff07de05341cdc9f304ca27fa167c2850d16123c24584a082f31cf403e81790e363c6212ec2850d1617fc1c884c108be0d8421e8275026e198c0e8825d13760b3c40b80d50fc2059425a80c50e8a192c4559458859f122c97d8f1e84f70a1409b821913450996142813704320a14344848b091a099213ac4c1050a1b5436886d304ea1aac353881f0c320e6c1cf8555141209ec4c4878514aa0b3c548439f887a04321cdc28504ea182c41486a70d5613042a9855115de25f43c2855915be0b3c54542758daa10641cf8275050a09ec09b881f0736295410c82cf0f0a2a421cdc285103e1a2426081370cc626245048223040909d61cf84190da61b4436a84c1026e0a14331843d09ca04343dc80bb0dfe1c2c13a8a9b15be1a24102826f043228044c48a4c84eb0a1409b86630912123c245848d0b0e24e4930827507362a6213ac137050a12240e88577022e1a847878274873f15542608419026e0a143318489091a20a4296857d28b21d1c281892524c20e7a2bec6d30aaa1b44260843d021a0a144148aef026e074424480bb0e162a942bb811704461a8413a8e7b147a28140e18f0a8aab0a1440f882915f9106620c89d084f709ec5744419850a1ab42a485410a5a106436986d1098204dc247843d289a139408687b901762b4c72e8a968a5b13041428ad7103e2bf421e867f0eda204a272c76128b113062be852d050a139455b881f158604dc3c1877f0aaa19ec08680930af20d942078a070e8e1d840608a71156606ac98c854115262aec3ed86ab0981155614284e50afa1dfc2968ab70d12207c56181370916123455c85550b0a08643568581148614c40d5869d042224cc55d814724aa32122c2c2850d1204dc3318577040a2a542a084431c962aca2c0c57d050a04dc10c8223148627dc9d3869d2a3e48546ab457d905a0a122bcc67b01262032296c285105a103414284e5103e2b0c235846914862a141428e4b156614b409b828504320b3c55b4265a556038c1324577826e123c18a453b8cf62044406840f0eda1d7406a931901cd147e10b8efe896715bc1a1428782220f849154137850e04dc4ef4265a4fa14ea09bc265026e207c30585ff105a28dc5158a2d0492286a132c137103e099428f85530aa2547c2ac84b30c162b7a259c6890d0607b409b826503a612cc10f89c08967491ca5684b30e8e53c43dc80b528de042c244848f091a3ab435186a711f223ec87a8939206e2b4c244848f0cba163a2b3c0c9019a00ba28fc60b15e1099609b881f04ca147ca5585ff15e9147e132861515123904385812d159e036428f916684cb186450485ff04ca280a2a8c6190aa115663058a4c8aab182c55c45538bfe182c57545518c162802296c541156d149e73081ac826f04dc14242658cfa07b429284e4826f09ec4f58137105a099434181ed13811496a5694f10eb21e0c049451f9ef604b406c44a98d364fbc22e924728de066c1084137826e276a1cfcae7091612341cdc6890a6109961438a2f0a4a0a1c5178a290d1204dc5168489091e122c246869904ca117c40d881f10521f943ef8a371462030421e8237096a203c5128a2b0f7215042c3839f0a6109961438a2f0cb619840f78a36826f267414389df026e09941b089cd073651bc085812d13aa4a542544419903e27aa1cdc54113a10d864f5827b850e207c4ef4265826e0d84132827b06da27ac41389c084f7099413d89eb13464fc441382c5138109ee132827b13d50e46247848b083109ee0e986870d02200433082f902ae4fc4400882704f610ec79993951556042c13a427b957209ec54a4265850e099457c432388ce037c1064265850e0994347839b14a10996143868104ca0c8a13dc8010912123c24686670f8209ea132c2870912123c245843b06da4874799920315da2a84556810b085e1f0419c82651272250c4a2884b0b8a170c1c8835e86c304dc14389df136e1a1c1b084e5905a20a455f4361936e52b4244836d28de491c81b810b0a3e0d84272827510522bba272cead0d5a3c221b0cea90d5a3c1213ac489091e123432e8360844f392c5294137826e265a102c48b091a14c449786ae826f04dc0a3814d270a268a09bc28504ea0814272813713463b1c272820513462a8c40f8af0826f09d414284e5040a089c244852728de04dca788ab914fa16ac87b41378916123c34385c5129e220ca37810b035a5424a5694f10892122441783d908e204dc4db93211d5a3aa486c82f90f461a9487a4527905a1a1c2458a431586200433082f9093a3aba113c227138113961028a2b09ca14964168a1a89cb282c34e84b5103e28da25ac67b03dd0d4634e8236840b122c24786870b8a253c441889b03a60d4410e8205080e0be432d865f0cc212d450d8a25146e51344148a30896b08744e09395021606b41e08a3d13d50b8e05c930a850b0a1c4ef427584ea0a144d1429f850e29442a08a4a850b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c2b9452d8fb2416a281c3390792408a00dc1610242006a265c6d52675073e02681ce8983392424244a18aae391a245c55b00cd09ae345826a826f122c09b448f856a0afc21041298252032ca7c415f8cee057a246cc9b299104de09b86ce891704dc41e4489826e20da01ec03d0b6911fe33387c1229d11f61958e0288ef4aac6f04419a3ce1c1c8dd4409874e4a948aa439b8cde296218ec147055b114c7f440b381be02ca14fc339072d09ee6ad8c2a84d71a2468a417998f218a486e40f3829630ba015c27b02f209ac9c293a507722cdc14f8b1901e6300c0158225179d0a7e13d826b02f24e149d283b9166e088c110829f180500ae156802b065620a460242ad863a2c6413d8179274a09ac1a88bcf044a0ab21a8c46b03b210f44c4815327fa4e9a18ec26b02f209ec11182ad9d8e2cda13ac92d055909ae0bc827b04d60d445e7839b180609d49c293a516320c741108b3687370d445e78827180d0d46135802b064a2e645b5843902f21174183848107824e149d293a7028e03743ed83ad25ea2efa135cc070812301c1cd8c0702f211745c1843300560c1c13d832917320a341a88697028a055459b8be901ae19bc3a880bf1d620abc3de87bb11862eb45fd884929a219c40f58b190d76028c0ce87a51e7d0996a67826b01024e3a0bcc419179e09940bc827b16a610645e78217166e087c1c58c02883305e45a9802b04f611dc20c8c03043229cc59b441982f251cc20c447782f2106423b9473180511de0bc843d08322d4c13d821910522cdc60281d729b252ac923868329e252b422f8eeb0ec21d649e280590fa905e66038821179e117c0bc94e9073505e65c18477177e106422f94d1175a10cc4008b5303a600ac183881d180a0ca45cc817916d511de20c827b08be53445d68b8316a600ac1f792cf166e0864601881d180a52ec3cb8b6b17d2035c1ef905288332d4c13d8b190436085410e8bcf166e1464601439b903a3012015c02b179e0e6c20c8264873711dc1cd802b04ea2f3a20cc419073600ac5e7827b16a6085c1c58b3688ef2c640158bcf04f6086c5a984190736088459b846b14fd1066603802b081320845e740ef88c603bc054923280570e6c1158fe501223c9421b8723180e2e0c2428bad00560fbc5b58d5725121ef440e823f04aa301489b878506122e62015c27b073608ac21b8bad090a3c945c19231166e02446038fe50e46117c34a8b19042a04445a987bd141e3bc47348773253e0eb45f48d571cfe4a5c0aa924504b64ce40159096873709ec601839b179e087c1128b53166e4e149d28827180e0ee6a37819b248d0e6ea6f835186a2301a142c6832a5d09ee1428409180a1e145cc827b08322f3c4108c0707362cdca5687a329c90e6e20c8bcf07362e0c2138821180e0a142048c050f0a2e64227827b060e1a541dc840d0886206c5d683a50f061dfc1ed857908ee3c9c5fd4419850a10246028785173209ec183869508be3f94048832b074a301c5f98b832a662d4c1678155166e38c452b8be888130a1440e882b180e0a7e0488bce84f709ec5c1839b053e2f3a1cdc285104220ac60383a318090a7e13d8f25170509ee142827b166e48c45e78821089e109c1858c071d8e11245a98283177e0f3c23b829f120109ee218839b179e2084415844f0616301c60283b908862eb43c1877f07b6256423b8be912061d9c443857904f50ee61428821180e19d44158c051c96204c5f48747007d0e6e16c82850d2a117c7f280910e46301c40e8c0517e63b245d687bd07362d4c7788155090a38c494f8be9017e3f5a1cdc66f051a4aac6d98893110e261c0f4914e85b7224c44a883b11ce0b6a1c8c69107350d862238158850b300c1b08351180e0e443628be918060a14a088b3708be20a4602952f065654e45f986450cf611fc344854110362fec391877f0c1602ec9448bad07de09bc58c439b81c64aac93e854e8723300c5c1836118060a14a088b3706a2301c4148c05289a2fa45f98a491526150434488870e8e258ca6986af0cf64d8a142cc03050a0d864168bce850b300c1a88c071d8e2d4ca56874717e620a4602944d17d22a1c1424351903e300a17fce1325750be634b845d087a45ac2658fbe82ab19cc2ab8154859f10ec9d2846b03b2502c93682c51dba054c9ff8408854339e453a8723011a532419f86e2853f48249558bf2850b4aac7758b9884f73c445fd427581e6208460340f38d3a48542358e69274a07640488675179e4e9c13a87230dc6355c07980b1021d09d63c2826590563012113c699044d097634c85690cf6203440987c7044f1034209950f0355081638584aa82f30a347bb4137850a20a44f284c106c210f409b845f090609d43c1877f04f61e5c03e93a70f5a516209bc28510520d8413a84c1091e122c22f81790d3a4e9c25a87db0e4609741028227035601f43d68ae32706251c4438ae706c2201426081372a7229e4524847c844f1dfc573420586c2130434e84b504ba04dc14286630d12089c102425d89820a142a9897d0aa1089e1b084c106a20a142a089cc82f305e4260845f050a20a41b0843d04ea04dc3318a53044e1e0c3bf8a47073e06ac525829f0aa61a2410241798982117c142882904ea05e40d5877f0f0e2b9c1328a8c82f30a14345882906c2130409b866302f2) (ReplayFast.packedGroup 6 0x54fa401cb3b14922e1a37bc6f7164d1dc64388b268ddb153458e46e192c24984722857c8c8720b437040a5814a4da230bc8010c85008623580208afb15043b84287885a0a1a138c45904e115663548d168a93030c015441f864a4c3a166d23d051e116c192841f08720b32170c3c305c103f622480fc86871dfc221839d0176191c4078761018205c41a140f3905a03ca1cec44301762042079c05501e509be1378ddb0a82378a137c5490a9a3752079c82d04de15f44018d8b188633b432f926b1b0a1154079426f905a09bc2be86ed0de6200c2ac426fa4d609bc22b88030afa0e7442187eb1b9618640a58617185d210e13788030afa15662ac839c81e7186407945598c32197c93584570d1630bc357814b12c24824425426f8afa3414401839d24d633e4229865f0c3220a41ea8d0b04de53c4a5695230e0a339c375828d10861f143578cf107e61e544b0833908563bec77e837084df186432f8c8310861abc137896319e2221c3518a4919cd0e762ac8c5d073a307a1c8c39118bd0e7634c868b0cbe20a4633877f18be4aac07184ed24120e744b087e50fbe1abc0608579272d185e33186170a4a32ea425ccf925563732421c6890d16341a420c30b1879096632f8258904f209c609483d949229646aa48399ac632ca2bec82d0afa15da322c81f1bd5176614981aa8afb15f458788030bb232ec6ea88390d12198c30c86af04de258c6d488870c8a359495f84911bad20e62ec87ea84b302fc12c48339052364a2ecc80308d620cc3bf926b274e06ac3f287610af24e5c2ec883788861f244074833961e200c9d387e527a2097441988291bc520ce9cb926b0cbe1a24357896112ca4984440877101ba4dc40a38829198637446f483d527d1209e414926b274e319c62987e50fbe1dfc060857918c2140c62784430176203a401c82d1005205e40f8cc4902b20a46854803a6f615f49e047eb9052376a37bca4916e507c65f2875116fd01560f88bc880a3096c02a805101b1030e37b946b018506d604281b5083d1f8e07187d9903e2fe23e8c81f17891f1e40f8b9e81871bdca0580c28f67207c5b847ab903e2d62061c6f7018610e434c845f1e4a206ca6887df074a1ccc369858d096a1f5440747a197e22eec59985031751030e2c686f70872030c34f86c50aba1854759869908be49ac792881b147a1ccc1d283f51b320d9c40747938872117c792806f09011e3e4148bec8eb71dfc3ad47118a2e1c423bac81f1c2117562ea881a86d719ec32c42b59d964c72127c43905860ad41b594d3101e1084127824b1e2d0dae16182b506d633f23b8c68928c1123622e81d908721204718848c86d70dac407476f9052207c63f475b88be06aa3a4c45922f91d0e40f88291b491cce04694ee8e63204c407867b29f91c8669885031a9109a6229826082a30c9496f826902a106d63a381b4859b0dbc16647198cc6096204dc5690e261c3c04d4713809a01242d7470f80ea01e4a34417fa6be034c0bf426384c646220bfcf2b02fd1bee87590cf04ee43521b5c36b08411be6a1285e6833306647a541279d96117434d81d90422049c05880068def030c361926b0dea1da4a91825d0d4620b45968bb5179a140c5d146f5905a15da379c81f1bb91bb640f8d0c8dd71dfc3c1807c8dc3207c6f246d9903e3652367c81f1b611b1e921914e8d8720b4360c82917a51ade27680e307391aa64168829103e37d2353c0e317951a963238c768d4754e43bf86698f0602ea330c4ab0e1630c232bc5690bce020c9bb46458d3611ac40d8e790efe05c208fc67f023d189ea1e82d0869b05a434d834d26a117662ec85db270903a60748b35162e04445d546158c2a15242a08bec8c2b2fdc2a68be48c171a2c3448b4e8bfb2e3c9558bca8bdf0a3c4d045eda7262c3a2f4c3e526fd17563ef85d5069236640b845d987e6010487445d58da21b543698349258505f63a180b109e501060be80410ba905f602085d882eb05f40ba802e8bb30f941ed8c4c8bab314c1f08da68ba32f9c2a08bf08b6f21e458945b58c8e22da2d5c82116b116463058b508b030cfc1df42318fd61f8c118426d804a15c48af4141802a050406c416382da058a061c69f018609b4121940b0833161c10c9444872f0f4c1cb4395878a0ce412f839485d320a4645426d84da111434c84690f0a206c3c3878901fa16320b1c163005d09b606182e904da502c414858084db1aac35682e9240a1114061869f06da04a4799940b0b1a1a0ca3794d9102229cca568cfd29fa12143a3876f04da070c0df873127960adc2b08b6516d2126c20c458d903e20a4606458790522d5a2c2c81f1052347a2c0cb57043a2c721dccb43043a2c22193cb13043a2d32174c82d103e20a45ea952317a507c62a08bca8187076434d817b05d21114902858108ce0a3c907821101d60ee406180cb1cca07c402a82cd05aa108419391211139160617484450b02117424082c50d36117410881731cd2076473289d71c624ffca7c458185d220b42becec70aef207c5ea4559903e31a2174c2e908ce0acc34f946b0de10ba6174951f27810ba60bd869b12fa4fbc22e80dd0422051ca05944504462c345828b09163a0f4c12f8311274e1f6c1744555803e004c0a041439052347207cc0f90285154e1d180308aa340dc35e41078f66)) (q (ReplayFast.packedGroup 6 0x358421d84810b163bbc0a083f4869f16743c284ff0d061dfc1a786f78f060e721a7c6f709fe1e3c015865f02822d1c3008687168a2d0c90b833908a61abc4a0834e8def13fca91878f0056197c0a686f7257e234c43185410ba228345dd46f7829a197c0a088630a822ea41cfd12d17750506a56877f2a4610ec0eb845f0f0618741cf80c102821d222cec4ff1ac21eac2ce878f0dee00aa431c6010d0e1abc617896108ae48249ec46f78c02197c4b28c2f08ae1f1a2cec78f005605343d544ff8d3e1e3c01586012816167451e8eeb078213fc29183eb0306250c85244ff8c021a1c43186f70a8213fc5ca46f7829a1804343865f0d5e30bc4b18457110e1bda431c6010d0e197c43192170d5d218e4b1888727b516763c7802b08be167421b822b090225941f5818310c61e748514863829e0534431459d8f1e00ac32f859d12cb15043ec495f8f06187408680c122fa05069e38141052d25760a7825f215d256e02083f3213909a60a78268912315044484957903e37ba430ccc11b5a21846f044ff829a115c3c88ec11126221c45e8957193e3254658823f06120a3421582ab09fe0aa24abc11114923562425c3091d3916762ce878510950c7618e94a9103e3702425c6010d0e1abc4b089632412221c42589572556207c65594a91b05255e40f8cf714b23232425c6010d0e0c7442594a90a2a115c6bf490b92161aba200cc8b0802346a4a9cd4f26e1251e34e846b1c564e92156c0271aa50a460a782ac804f0a440138d4e926f150449b48f98d0e197c6f4856511f213b46f14943829e05345a348d3a95a075c21b913b218e1d043cb88d284af1a742358e69270a4e940ec843d147a054c12b493faa721dfc9d38723017524de2a68e0e926b053c3ee8a771fd2114c652492f878228f2496cdc714ee336a491c3e11745246e53b88a4880307442b2876503ca044c20049198f7e492247bc72304f5162614a88f689f313b45e544018b12100427c49158c020874790490b8a82378247dca591b511fae41687ea8f1f23ec079878e904f20a468940fd84462cc2079c0f311f61852079c0fd11f603cc3b7890b1d8e4f04416882681e723ec34f855d01fa242c2ac869b01e6119c9d38ec704221bc42ed86192219244633d951104b9242e47d80f301fa1634483c43d1db9240ea628a928ddb0f542158339022a38da02ec3e10856017219bc82d183d03f607e833701e61e143ad40fd866e03f410f88fb0dda20a463346ed8d3e1dbc42d88d081fb0cdc079869f0d3211a447d80c30dda206c3b787870f12157407e80d71fa220a4a4748fd905220b463348fb8f0a03ca453cc3d1492306219bc0f3066e08749bd83cb1ac2161a19bc0f30d3e1a64234878510361e1c3c488a70ab203f419b48a781e61e1434f855d0c2a030c453858d10b6035c7e880bf2889229e07987850f121a64061887110b612d445348f788c24c12478cb21017e2d0212cc54104b1234e34194ad1c9a0e7244fc49b29210cde4148337083f20b46854337834a49ac19b868b0cbe20b40d2826f113d0cde345882912c2482495d8bc2864f0fac20f42598a9a3462079c0f304b20cdc19380c3118616de40f8bee866f0964079833710b616dc167858c8b6f03cc12c833710b610ec061858b160e2c7c3a8876f045603d42db87970f3a3074823458b843a1eaa19bc0c30d3e2344461858b0d3e234419b88c9903e2c7a461c45f0d3208449f781d9087a537c40d81530fca10841d78343065d0cde9f780dd08be1a64108814702f60764061822316562c9422983d5114a10f4a6f881b060e054c3ed933f0842232419b92408eb720a461242e788a60b9a2cec21d0446207c64642e784be0b9a2c5cb0904462c9a12cc0f304b21a6422f926b10361f942c58d871052207c6cf8da10efe0d0c25a80fd1afa36742818ca68b171a6407982590cbe16740f684b50d061d6c45480c30c321dc446188d30b1620a46d148d3905232a2461c54d173922a64148c488eb7167407981ed0d061a6422f881b0fca1f7c3bf875b0182139406180d7012e537c3ce803c8b3b1f1c12cc2590b3a03ca12cc0f304b222a245bc8291b7922a634c845f10361f949358bb91052207c5f68bef0efe0d0c25a80fd174e21665f385031661096612c80f28e3320a46b9458b82261c640f286390c6e222c444892b127a162a18ec81f19ad096634c845f10361f943ed926b018622740f684b50d061824453831d288a185405f896b14922ffc58e888b11120964089892b127a18e431b858b8a0e21642c5431d8d3212d430481ed0d06030c1a187a10d12150442f86af12c2258c93088e3110e15f49ed8a4901ba2c045958b29063a4dc2453d26b01862ddc5c08b251052140c5c3834316e922762c6889b0fb2217c3d582cf114a2a4c3a88541113a2c7a452c81f1679227605f8a491116221c4958963113a227e30c86ae913b18e4344850703e22fe244dc81f1711223e4148cd29107052c1ea8ec090f315042a68cd490b31d1c42c4873903e20a470642b188661d444008a49017e2214445899106e223041584871903e20a46bb486f903e309a435c54128d9218e40f8d0090c31504a54485f8d1654f242ec3d105e5216e34181ec8b3b196c0f6859c90b31ee4a2c4851a78e4ffa427cd8114ee32a2425ccf3190e29dc611484387c2) (ReplayFast.packedGroup 6 0xa8415dc52321490a8601e80bb028207bc763878f01b60ae4200818312b507bea5695230d061dfc22481d708ca0f443c2895e8283036c0f740fda93a252a06dc0bb007a1e3c22f82cf00561254a0580db1dde2d345dc912d174d036e4698140817700f407e803d01761fac05d803d0f1e12f406d82a108d61a743c2950727090a860f7878f0056180401e869f0306100485285230835036e3c780bb007a12f401586010d3e07bc3bf80db274e1e149d283a10f061f848098ecb018204ec2bc8629069d036e05d878f007a12f434f81ef0efe00ac30086630576053425f82a108864afc29183d1067e036c85244bf8c021a1c44288872412258ca1b80550d5d12f64168cba8837198c15c8601097a053c20d882d1b5112f64168dca869f0d3c82f40dba6921b5c1d680d501b637ca150c82d05410aee4168d04857320b46ec41ef807a20b437940bb807a139444784ff0c021e3c01e849509ca12fc05d869d274e1c8c25a81d9087a117c34f86291aae1b8c3f687ad0f6a51642108777051e0ae415d9485258e098c4148d4281771a740f7865b096a02ec25e88b714b2222449e8829123238222a6c14d04d113963c7803d097e12543c1869d096a10f434f86290c3215042728b308a831f649d344e58d3a12d49d3877f0176035409f834f09ca1bfc84644bf892a00f43c7869f005628f430083c1166212fc29183eb0306100485244bf8c02198c5a6814d04d22e9a25ec8291c150b9e47482e6892b00f42db447d87ba09a220dc3c704d309a452c44078c662132200c14f029a33ea1e8c77f0ded05063c2814087431dfc9d3836b8f061f8406a80c1106d02ee2218c8f07d64e9c3a287e701aa02ec41b87091c350d3e08881131b7504de25e84bf026d0c761d6938485d311543ee8866854323ec65d403d905a00f20a8d20b0287109c2278a10807b20a40a1803d17a5050e04a81d9007a11740a1843d02a249b495e94ad29e251bc92395090e0a4c9c3bb820d0e8210841d0810082a300f40a88223288905463c78143012a00f412b8829288a1524300869d096a15249d3845d03b22ffc2b2831505422ec20a1c0950f1e050c092c125087611740ec93a7274a0b14391815304f50496936845d03b21a749d39385058a39a439183ad004e39fc94f87930249050e01e8143044620a423e4143905200f43c7814302a21a1c300865f10e211f4524888712c60ba435741519c2a33646ba87511526383a0a1c03d0c2a1e3c01586010d0e197c35789630f1e025421c93a70e4611740ec803d063a09ec20d94c8812b20a401e81430ac62f4c04a821d0b0d02562c3878f0056180432f868303de1a1430a86af12c248240a68c2f08ae1154101882901ba52b4a78870517862e740a8809485d315043ba426f87a2096644a88e705e5050e01e85630286069440a803d0f1e20a46618ded04de0534300868b03a6197c35794a9185e25846d78407257e23e20a1c1430446087417441438f1e050c414878f04b210042a685410d1621e41b592bf092a0d3c449888717862924506871886d724bc1b5454d829a1804345865f185e0fec59d865f0d5e258c443854d0eca292495f871888031e3c12c88290d16197c66c8d7518f629244438963126e1aba12cc57d0287050c414825919161804343865f0d5e52a44b0896319ea221c49d92bf080115f6414865f0d3e28f42a4857d0a7a05341e0887906d64afc1f58629030628ca1b5c54106d622244408915022236fa2bec14d0c021a2c3578c2f12c6115c22a888717860faca35884e8ac700f42c6454d8cbe1abc4b18887295229246af447d903e336a1b5c54d0a82197c43c8a591b7d0d3e95d8dd2863b221c40f892c84d3044471a403d8f1e0d3c0ec869d274e1f6c18e847d1d8e00f411186a10d564e949c28cc1197a03740be81470afa24cc92a87810b8e32fc2b1836a807b11f41a787830efe1e149d3869d08d609a43b49539088e24fc2bc87ad012e1f544a38e310e1a296c01e42698f1e0d3c18e861908fa3b1c9d387db0f061dfc3c2865f0c8a1fb42c584430c861a1c13485410d5e25844b188e3110e20f441c8935195909a66c68cbd1b5609a46e646458c32197c3f080d5018215e441b86430d0e19142a086af12c6221c49d883d195a246465f4645997a36ac6ef85650629190e6f0868910c111f61a7831d274e1f6c34e81d90f1e11f411186a10d564e949c280dd02fa051c32189570afa24cc92a87810b8e158c32c88170cfa191223ec34f063a197c30c86430d12150437086ae863b1e3c167831d0446502c12b88a4863b1e0c9d3878f063a11f421e87d98fda162e3bf8785274e11ac0ec87ad0f6a54e42c5842088fb0c7427f86010d0e0b3c32f89650d5e258493088e308fa218a2c5c29719be254a23ec437274e1f6c3c287d90f8e162c2be847d01ba1ecc1e09371028e0bcc3e848638c02197c34389650d5e258c443891b0b3b207c5d9431d89fe1804167878f274e1e0c3bf869d0d3e1f8406a831d096a03042728629106e1bfc09f80e921190c769d387e10f061e140ec878f063a10dc4a38c2a863b13fc300865f0d0e2594357896124c20b3c3c293a7063a15f406e9371075a527c2c5c65f113a1f1a27fc78f00550d3e3c2878f069e00ac300868726f6197c02a86af12c248242fe8b48869f1a7c22f834f11a2))) (q (q (ReplayFast.packedGroup 6 0x9e013846b29a209c401382932a3e10fc0464293905a09c449f857684e3009c23594d1105a1b0441686e10aed095e21b8185865e120a013c0270d3a11ac0ec818501860ab20c2c69d274a11ac6a980b1270a07644a382711a9e1e3c7668755086e3b2c12b93a70902120c2ed883d06de0cbc3cd860927961eca070c8a718e9009e34e846b105a076401393c1274a4e14734894708820384809913b0f1e0612013c8410d3a11ac0ec869f274a4e1473489471aa6404c01380b1066230e42ac8443227606143c78ecd0cfe4e5c776408d88d607649d3808d0e460a4c13d48418a821bd2013c0c3004d20f64b693a49077110c762437f86fe1eda370c4430efe1b8216fc5ff00550b7676380ba855b0ab49c242db90d62922100c1d302960b6c10082df05ba52fa163c451058d054e0ec846b274e4e940a993848a570ce422992250a55208e22b8822906f3aac1554745a68a1d1240bd3d1102b1b4492241778672097c63e815702ed0b1e10d82c68f6b1ed48ad47e78f4e3e9a084c40f0211062600b801303111f667c690ed033a41ea0a9c1531d411ed68bd82791f5909fe8d4917904fe3eaa3d3c58b09ba138c7ca4793a85a0ada328c0ff2605176620b85d88c971c8c03e40198c96194400c42d58e0e0b52386c2d105a61c3420b92f28a830dac22183430f0615023c3c3e512b10e5e41d88e5072d1e063bf93a70e4615e214dc42b11b20a6c41d40938f06024a203c111035a101c1344777822e1efca3b8f128eeb15a49c0435186a24e9231ad385075a4e9a203c40710f9109e3df81171e22492c8e742ffa5760bfc4a888930fe2109a30ec14b07aa27ba29dc61d1dee0602213c8d9050d0a760a6860704d1078e0e8844d084e0ce408893a70fb63fa413088e511ce18d444388d911ea0a740f144f189e214ec3b687c301cd1d164ec94c10a5117ae2218165102617ac94d47339e26525436b44f18f0e1e242bc44b389e200ba08fc11f0eba1db407381710f8a12ca08fc7870f12047a38cc0e326961c26a5e933e81ab1d743b680d48bf717eca7a405188921a0ca5a80508def3a5c958934a869b0d34a7d46f3a3fa045c78146eb94ce0a3418588dd118229bc15744bf8efe12fa370c34307a112fe2ea86eb035605c43e1932e81271dfc2bc80930ec212fc060415182a24aaa1e8c1d9274a11ac9d38cdf11ed0d0e3c1834286d71dfc1e8836b26911b5e2168f1a8d4310b48fc87bf1de91a268fc94651e251a16342924b23f11a1608b8684825f038c2a74123824604bc01746858f7e299a2eac6210aa715a448845338c42454225fc0d527910c562b285f906290d561aa8b1b0a662c4c34285d50aa605147788497097e19167f280310d11049e50786931dd619d409345d58c8a154a246c45d0e661cf40bd81d9087212342ea46458c8a12f2344c5db0d791a165898553092a478c20d8b170122502c58f84bf0f760adc58a8b0709da1a12322c6930c2f156c1764553962612542a986710836502c32287528aa72c4c24a8689083600ac2a984971de2283c0ec8b1716022c1c0108a1f02a6353c1388b0a8aa72c5ca058785160207442a984bf0aca2c0c58a8b09160e1a3c30b8751118a525c582468981222c7a24acb1d01221252320c339022e1902342c53f117d196e789946523f9154e21a8433182114de29b932d292114ce2998b0e8497092c01745338aa62c6c1aa8b13104214ca034c78500d114ce299878500d22c7c1d194e50c8b12fc01845338c8a214c2d285328c8b214c735862b06f214ca2e3c5650b8e0baa321c68d1dc9158e40e8c688aa72c744158b0e86270c4c4208c6686270c4c1868c368a33206ca288723011a1fb42e7950e89cb110c0ac42579186095a1c8c4b721610d561c8835528160d5458d83910f0a13945894127824e3efa272c5530836024425f80d7163e158c3cb94850a323f243a884e51865158e24291530455154e20d84bf0d2a49ac01880638d7a018c35d42b1851a0ac2205c40b25550d565878b1b07220d541d1853390422c7a1aac3910f0a0d52262c411052a13121cec70725461e9a1aacb1b07222c4c5878821161e2c241aa87830efe01a45838533163e19d41ce45338616113c5808b0b07b62562034d3a708d6076434a8677294238c49c293a503e6176c0be806886ab2c1c1aa84bf163e154ca7243559606332c29e835500562c7c1bcc52506f10d5632288972412211c48081430c861a3c2b1835509da038c299464598fa2c34321c1ef163d171e2e3894d119918ce05f8e9514910e461c88b1a8c3319b43a780bf149246b4a5345ef867e0e0a1c8c4bd01220e42291d12d00550e4625e8523163a17bc4158c5d188630dc4b58c131d8e0e422f7c82b18ba30dc3a785ef182619b452480bf111624aca538c5e8bdf112419645b786322c1a291cb1d0a4620ac62e432181d2416a16ac32105a9162e8de91e509c23e822bec6e507be4d0a2b1cc57079e317a291c4bd088e0cb433a8523197220ac1c8c391183d148e4158c428a33035c25f8fd489cb30d412f8c28897f2c0405f8b06897b2c7424ac81d163d106e7f2869503ae19dc8048519290e1d4c7be949288031004410881d18cd100663f882b18d10e860eb84450bdd0d3e4148d9e8543050401e8872828302ec01e878f0d3e036c0a08ec703de060c15c86010802) (ReplayFast.packedGroup 6 0x5340e8856502261d94a2788852412251432181dd040518f62ff82db8cc60b6a186c455061918ce184823f051a20042298339078a22ec4038f1c8beb17d42c2412f825e49f44114177878a05da304c3e1080d180619c83c50de505de22b8176841b4a0479b807f041903b6076820e8bd7334434386af185e25844b181572412221c9558d87044a328c6c491fd1aa117162ff8584860325844b19209110e31f4180430d861a1c622e0c425248e51bc05a810b0dd5162640087c122610e5622b83948b0b197c448458389da190c492889e82d305a40e4412387da048a2c0c42d0eed0b561d382d48aef10c431945598d223b821bcc9b706f10d3e0c5834e858b114c162453b8be61e9a06dc18b01b50066209801881b30d2c06c40958696025201ec4f5007902ee0c580ba8a5f111c779426d83b609b223bc477168113fe11f8317226511de10c8b2488972d1410c8b28883f0a341848318866f10ac11f83368773249c49d863c87332de410f8b40866f0f147964323a70200aa18cc339078a21b2059c1d302ae02ca180c8391b950b963b3878082130744059c45306721a1c1e485ff0fba14ac1cc863f24a5006e926801b02c202cc076401b88ce0c8c10881210036193408442dd817e0ce41e486a0857708fc42542ad86720f2439942a186721cca14bc7ad1b8909ee22f8a3d07e23bbc1e541ff82ae2eea0d2c443034907760ff852f0b8906961f88ef882cb1e8ca564123867e05ac091814183ba1622079c1bb2709038618c831716c100961a5802501c203cca35878511f903ce07980e1069600940b281410559059634f86c50f0a1562079c0e1069651ac01240e1869600943c2816501c20a843b740e182ca1e3c95f8c7901e64c8c05d81a50eb61a2c46a86af12c6221c41480e082cb16341a5802504f64afc34f811f0c52059213dd2bf023e31e2135c68704d508de23480e705e2356a0b2c69f0abe05920d2c6630cbe305a0ccd42b25ca3fba0c8c4d923ad05e60c8819881e70d2c0128785034a03cc2dc834b004a08dc21b846703b24e9c1788178846f1a7c47e855910760b720d2c0f30b720d2c012846703b21a7c0d293a70f124e94180827b088615620d2c34b004a119c2f141798f1209ea0b2c545221903ce1a5802501e610dca5984ff0056163407984370696009433f93ef102210dc23381d90902500c24140f381e60d2c3c2802481e700ac34f855910761e3a06cc095044a009c01280d901e610dc22f848107d60f2c77785b903061a7c1e593ab25962c3458f8a270fba18a458b90c10f76355c92e90be81e703cc10f80d9034a289c63088fd103e31a41b58c5318be038c37b40f381b20cdc22f83cb1dde21ba06cd37b086e180410e85b90d3e117c24083eb07962d1c59f8183290a289c0a7825f0c5242ba012c095004e009406c845f086e16e407a848107d6060c60e92cb201903660128437089602541128027004a03cc2c680d928160ee2079c027012a16e40c18225004a03640a686010d3e0aea06cc4fd0b721a7c0c180d9290a18b4300881f1a02257467240d981e64afc06c40f3828200f441340d98b721a7c31481830c025134852814f105233fa012c82d01b2009404a8027183e207c63492bf06d631845068c5281b3009441682e50281009635488fd004a1b1415640258d52009c06c8095044a03cc19892bf0d3e05e40128313017619fc3008465088616e431481651d6a44ec409875d0a7505e695f85b903061a7c63c8629214a05340ab882d18a505962dc869f18f218a40bc90a5029a0c4a079c02701e5009623284430b721a7c0bc8ea30cf63b7c89d8741052e0074012818102ca426c00785810b82160c86d40d98886025401381d70d0603cca7894ad0f921f1411b846522764f7c06c83770bd508de2dc869f257e18a463c8183214a053411b42ad807a1faa11bc157178620bc62940f39052107a04ac02b046e025427a938901e508de04a9389046e0ab215cd2ab277e23ba11bc78f012a10dc013869f018608dc23b821d11a2494441f86810572480a23bc2250f1e513406183b98f66207c5fc8b89061254ca11bc78f0d3208dc2c642ad812a009c5a682ad104e1a6411b8584857310dc22f885109010ab6a2687aa812b20b415c865f07720ab411280271a121a2c04a881f1bde536495f8cc11bce086423b920912c2242a04ac09518c50ae61dc82ad05710ee636183430de90ab615686c285cb3ba42bb42c5851a0c2417242ad9dd21bd212bc0e317f107a69558893110e07a4a9942259716207c12b938904ae009c1628225043e08646ca94d9194908966768cef044a0ab2162c609004e1b041dc82c5257e20b46c88d8f141a0dac6c246c18c120d0c16243b9905a33b2174c15705d10ab6a6c8c8084af0ab412b8c3f004e33ac10e881f1052360c6c0834fa89a036a156c257105a35e212bc027055a0ee412b834f1836207c62592bf06d60d0c6228c41141a311a1a7c2570772036ca2687c684af22a42368257012a0d3a12bc7430d8a117c12b42ad855a1826416883286a30c6461942ad855a3ba4162c82d0db10ab64168c43007a362a046c6dd1e0d009e013882d011a2e8ca05829390522ec2046c08d004e20b45d183510b3909c66e084b71b71023634e8027105a02345858ba3017608dc2ce408d804e20b41628ec70d9d)) (q (ReplayFast.packedGroup 6 0x6420d8c0a8177030c1f8949e812b10fc1f6814102460cfc9ea816b0495009e2db8b1c804b0fd42424019804e20b40848019004a2d2200cc019004f00943614019804e0254a9c877f0cd2006204ac785004e009400c8ee9257e0d0c1b5809501b20b7c06780bb0d5a20b45068bcc8177006495f940729b202ea067c025105a2ed205dc68b03f600949da86af105a0c0200cc025003220b45d140278dea009605d80cf004e09ec9c48024804f033c21b8019004d02ee05d858c804f3b7401340cf8176006414940bb8176036c10f80ce81b702ec9c48d6101b102ee084801901b6513405d817702ce0094585416781b604240b38177803209ec225416781b6042400c81770056059c0d281ed06d61a8c5bb8b41141a2e020f6c01928162dd20d2d531257e2dd20bbd44d021200641a1878517522d145d3885f0449059e06d944d02ce0a64084860b003205dc1b581a5044a17fc0f68b21169e0b6c5a641ed88ae182c0f685d10aca07fc1748bba83ff28342fa41eda82230bc2f581fe82ef00645948ba90bfe0b6c5d341678212182c00c92bf097e2ca45d48ba70c7a00aa06dc10901b60f2c01280ce821300643c2802681b74e24067c0190b39030ea74832b082e14ba02ac3c304a500f612b8b9e8033015436180550696117c00c81d9274e1c8c9c293a5075e163421e8a3d29be054c210891301864a7ca2c401980aa033c00c803d28e2106201ec01928d601542c38019019e20a42a486870d8a01545ce8bed0bfe16145fb401988be033c00c843d00aa00f4a6f80db08321a0ca7894ad2406491c08084210e820bc49e240db8d5a1aac21e869f24d63ccc46892d10d0653c4a569203248e21d469191e4807b033c02a858701b6511442d802b0212059c42d802b29aa4eac02a8829163a00f40a683e117da13c45ff865d123204542934109887a117c02a818481b701542c380cf0696198c06d8a3d07820fd493593ab00561534639810881f32ffc2818bc281b710f402a834b0d3e4a7406d802b24d607b433d867f0c2a157400188290d8208fc5c340db887a036c02a81090c2a4abc3b6816707de03e49f1410981b61a2c02a810902cf20a48968bc28213198c0bb81df00aa3c44414880317fe13c45f640db80aa30ec331868b00aa036c4499209110e2584788882917fe19ec2a281ed05be1aba06dd2ab10522fda067c58d00ab033c02a834b01b610f40a9869d096a513421e93a70e461e1416780c30656527ca9c8769253e1c3415a937081b7033c9d387db0f0a015416780db28164e1445287c71136088c46481670211036e067805501b6125c44d40db819e1e143e393a70fb6036c084c7d10f660b9c14f40db819e1e143e38055059e2294a088e2d24d623249d58a77110a231c3d98111051a10b41ee8309047e11f4202863e819f0154067940b0d5a117c1a580db021210f4931929d0f3a000c5a0823f167d04263d580db80aa033ca05845f0696036c21e92631dd60c1c94e821f01ea08641e592e108ee2ccc5938f33047e10ac071828d1656396c18c40db819e086410e80552816226c46488a5259e35841f787c701ea0424a4287b30fa2097c72f8202819f036c02a80cf069e51341038b0d16061e3c291420780aa182c06d80cf289a087c1038b4f168e2d34590850316a254c433d89031681081e02a821f040e09ac0158eeb048909ae3c284bf171a2c9c2818b96848b44b45c6421f88be52b43cb9268840f0154a26821f040e00aa10fc055289a0d2c25f87a110be21645dc4207873e4aac44a88e70bfe44bc2c28bb882ef221c4b185ff0d5d036e02a926b04d6033c3c2834f289a036c9d5821f1605036e02a926b005609ac067843d0f0a024ca2683ef259e4f8ca4f830702ee036c5a78b410b222d3416d8b2082ef2e5c18a8b2681b7036c59985c51661036e06d8177062a2e020bbc28d149215dc442823f24124aac5b340db862a2f9a067c7850f5601540bb926b0056182c3e3810908ae081c4498895110e22f444082451192036c53b88a508761a043d983dd122a042c0fc80cf016a226c21582ba848b225c465805507de0154a4f889b051a1ecc18482ea843f2c4c5848585162905de3c287ab0fa2182c3e384530212081c44b88cb02ee226c16287b282ef1eac2a481770f6504263f187c680ab0d2c37a882d00aa07643c293a708d63b1c10f93c1270a251c71682b3028e0ebc015902f171e2cb45da810916f1087e37a80551d8e20b45e58b2d043e2f3433d82e50f020d945e4874715262de210fc3150a0600ac059d26b1769015637a877f016611943c1801900aa4ed410f9247089252b4a9182d9278a45f40604055816649ac41686f50126379c0158b49179a197418a8b2d136e1e1402a86ce816720b437a834b16922ed42fe937b048a4ed410f9247121a52ac34194f1295a548c05694fd01820e643d780b3064517f64168b49176a115419c912d0a921e145bc8b8f1692074c5e585fd01ea038c4498e572449087e3c2821e8beb2d1c5de85f517711b66a9c87690f5a1cc43f6429f878a0a7a367c6870d5e258490485fc84a7109476841f3a68a094c0f9421f9686087c5c746c190521c82354c17d0cb11a8600a84ac8cbf1db43ae81708c7f3c0c0f3460186720a3411f825f078a3b0c78e441f885608fc30042038856107a0eec4351002) (q (ReplayFast.packedGroup 6 0x29ac2ae87bf0a8647aa120c32907320aa41f88325064611ec747880f10220c8433f837501ae23cc05f8fd31dba234201bc329064a116c18b824107320c6401b8087059e5304178836e806f1d1c01b4317864a3b648bf94c106520e64167d459055320740a0403786460e640e3874d028210f401b40df83b20bbc1a080de8433035c05f900283eb11747128cdd102e1b4c339869508be07645078e311d961d4c35c8f350a51068e37481a31e923d520d1c1a320ae41520e3d21b13e20dd4191874f0731070e7388e731c42063c74441a7819e086c1804109821205040b0946f248e042c05a81a702463bac1cc831903860c8c09483f52479070e1cf831714de530a0d3c3190212050492380b528de042c1cf816106720f140a2947106450516215828d061208fc1ad82a88213036c0a28301087607d40948125069e0e7c22a81d302c252cca4292f9021105160b0839f024a0d3c21d814506ba19f422f95270f7a0f1c217833906be086446b802b11c61a64a758756828b0f1c2178801067204543e0835f11ae036c22a81d306e252cc091828d28160c8a092c2cf028a049425480db02810496015801b0249067e3ec81a71ed2067c7a941a78346069c831416f82de071c0e1836b0241071e0bb80ce82df033c1e7839e82570cfc00d812b0882289ca6c802b27aa38a40b783bb282e071a050c035014205721eed3af26c90f2e88b85bd22090d567ba844927c2491a113c50b000d04362b486750d260d1412e85d50cb21cfc1138171021a1c94299401980320d521e1c0190dcd0ebe00c9218873f00645e04399803230221bac01917d50d7600c8bfc869f00645aa432380322e12190c01916710c6600c8b6c861f00645fa430180322c6a175c01917bd0ba64108bd285cf208459e40638d2a018a16fc0d3281d0b6e33b921d018104be348812e858b184c44142bb8d2e48cc55a815a856b10a469a8e8085470c441878bd2852b11a40084293881a121a13dc7851d9509ae03c926e84b70c1c7f882a3054a3f6a12bc13f0641094e33b8ac684970c2c66642458b76183400741a5803600aca7d81a5056506ae85f81fd2095030e33b801b28c600aa060c01b0056030c090801b005652aca7894ad0e0a53f4a249247018206ac23493d0844b145c1d342238fce14ec2c584df2385030634c85250181087e00c8bd1170a0c2c5cd41c380322ebc1ed8bd08253006c01580c30251059e0b38d4b0f7a34aa0b3c7bb0f7e34b2094c019005a04a4902801b005625f41b6885b28161f4c6e184ad0ac21cdc88e91eb23960adc26884df23be4fdc7d6402d803600ac01680c38c461a4ca43402d82420064341836502ce033a00dc01b01863b5c016801b29ce048610e8140805b536400dc02d083604840e180c300361e14410821e83870364016412180362e8a017cbe317f230045f7849b0bee12dc8d8401b805a106c017802d0cee030c2dc81d701b21a5423487851cd6004435d801b0dc6355ca2987890ab6043c3979205249a1434284825b22aa07040e18121025b088c4108d3682430f7c3c99346805f00b433b802f025a1894a7686bd0d7219342d78375269d00be061802d005e1f4c33b85b903ae1a543c28e6b030e1aec3f0855b01ce4814926873703e608948aa8fb10242070c2078a2302d612cc32c42258a361c42111cd4d105634e2017c4610cee075c22494ab28de5424a7894ad02421c143ea834722fa0a3c14a84c5005e154497b816a84330ce41e4933d225d006e00d848a805b00645d780c30432358400c82250446086421d836d005a0f045e08bfd16da2e1419c823f08561f743df85f906ba25fc3ff4225818651ac10c4223a9aa0862060c68303ae53c4a5694fd0a22030210cc01917a20064061878502cd030e10c841b0185087e4158dc681870864a7380d901862ecc4108ba2843b208406742198186058410c88212712033a10cc01901860584a6c8c0a83ff00645aa8a0d1781058600c8bae818716e40ff8161018506962068d6882c300840b040c3834a208406141a5803206940ff82cf17a100869c280212749030696080c0804339ac01081b7015245520b0d38502c211ac9d286770d2e075c7188d5329da02c432c94510ae507fe06188210432106c5a4821903fe030c10e8b79043e2f343128e6a843f074c33b88010cce52ec3a98bc90a7a2f2c3a88583178d087610c86770186111490292772406042c34781d3179a2f242b286670bf213e42c442198432033a084c01917362ff43e08108843300645aa836d087600645cd8bfd17ea3ccc07186f71781081e33387c11276261c894858f09ee11fa0ffc1a50836030c40e8bd2834b030c06dc019103a3022061c0190186036c5cd838b173d030e0d280c301b60d2c2dc94bb1cd62fbc3128bf907122f8c600840925e21f4c25b849b236d0696061838b01b5030e00c8c0b01b6030ca91877f003253c4a5687050f722e1422486830696075ca5592470b821f549e28bc108ca016206dc0c301b620ac60640db81b606920f6c4490505069606181778032059e4158c0882830064605412380322e6a084c019170a2f045b6842b0c01030e08480c3021210ec79981d729e252b4923946f02024f7c52e410997aa033c06dc34b01b3491ca5594f1295a1c1434181d70d2a53943ea8f7d2581033e00c8bd08187) (ReplayFast.packedGroup 6 0x4345e98ef129a60bb47df82270ab504360158105181a03e45ab810d163a045c21481eb00462ffc07c8b5704420bf44f7410d8732188c08641eb81f22d5c1cc83cf07ca078e5e1945b1639008e011810d87320414606867501f2316c5ab4023873203e45ab86970c4a187c58e802b03c604340a3814f00462f0a0f1c39901f22d5c0828c0d0c3e0be45e98625163a088453e8b3a821b0e643128b1d01f22d5c0828c0d0c3e0be45e983e5005617cc34b810d1786118c53f8b3b103613943ed8bb1038f101c3188268821b041460680f916ae043408bcec7167504361cc8625163a03e45ab8105181a187c17c8bd307ca19d465c92bf170e078c5d8410585d204345d887bd020a2c7407c8b57024a2cec08884350cde0e647788a0f00f6051c4028697022e2f0c14388d711be236c471884913163f941cd81eb10121c8c3ed80b51fd2114c5ce82fb28d62e1c90d82a50ce61ae42ed83032512108a08bc10d17621ef40828b1d01f22d5c0928b3b022211741cc8ef1100a3f941d6848509020bec21c8b870ee607d45f64115a3c600aa086c0f904ea2d5a082c0f916ae117408294d1176104161cc80f916ae516c5e1897d0056049459d82ad123a2ffa07cc39901f2090408a8b1d073203e408281d3021a00ac34781c7181a07e4339867117da2ffc08b8565143e081c5c388e5087251ac7998b6f173a2f0c9ba8394838f071c07c41f9821a00ac3478115163a0e6407c81050d2a3f9435c87db0be618945ff8be10aca3c4c49c89450b8612dc5fb410d822a2c741cc86930c461ae4082834b073219c407c8115163a05443e98c0d17fe19cc5f68a1f170e10e43e0862328d63ccc5b78273173a2f0c1e2825f067245dc36b87f311ae238c14f40f983f200ac5e98115163a04141a581fb0732030459d92db10423034935810d01f107e61cc869517a6045458e810503f6006c59d92db10420c546068bff0cea245a08ac115181a0ba40fc802b029a1a3c082839908363f9459d87db042a181c30441f9873207e45e982370483106c59d4237a4d62f0c0a5845503f22f4c08a8c0d020a0e6410a866f04c21f6c7f241f9822a0aba0b8c20100a904560c5810506960e640e38bd304360f6411b81f902e20fcc30f811504ad07e611b8bc30296041419c81f9038e2f4c1ec821b08a210940c581d303f600ac0c19437058e09047458893088e0a6c5c34237820a07e40e38bd307b2086c228926b261200aa0b8c3990cea51e208ac449020a071c5e983d904361144212839902e22ffc08a8613065a0a0c11b8b9d17863b0402a83390c7608020b8c449048200ac1cc861f038e2f4c10d8105065a0a0c2a9825d28fa2e745e1853d00aa05c464e4241838e2f4c0828399286e2254473912f05062f0a0fcc10b022251bc59d41c781220e620a8c6930c463efa082cbb103f60e64170810504a605445e98fe509fa519a0a8c39908da0902082cbb1020a2c749c48bd3055e0e645d88105163a4e245e982e10d2a19d4221832d10261f2c3e48283173a2ffc5e18a0d079e00ac31186b50a7a05c45c3815117ed05c61cc86950d8a1d7c5f681710d6e2fda082c2e117620e640c581c7167619dc20d844117a60f9411b8821181a139419694ad0f960a0c20a8b9d17fe2f0c3098105112a48244408901035a050c0858b8703f20b2c1fb837a846f0e640a58bc305060aba0e3c237038e052c9358bc2838f08dc170839917620a245e183d5062e2f4c0488fe5038e30343d68b9d086a039c4fa87cd17fd0c5e1cc805923c62ffa11bc2e1176200ac1448bc3141a08dc5ff8bd30f960aba144c28917610b865d882e117a60e649c48b1d08362cec10a823685c30e645d882ab055f2084606424184824b6ca738b1c855719d47af4289873211942728c0d046e0ba20e3c27516ae0e647f287db27122c740a581c7112a239c42e8b6e846f09d45ab83990122303420d8b3b086a3f943ed9389163a117c21b822b09fa12045e18b6f0782052c0e389ef112622545ff888711ce478c73682f30306355c051810b173a070c11b427587323f943ed9389163a10dc7788a0f1dba051c11584fd01ba2e741838bc316de097c962885c84a70e64349825317a610dc20d93891fca08ac59d8b1d0e4608545ab8ef11dba05cc246832e84a70e642368241163a539ca8f92da84830e64110821b16762d5c0cdc4411f62094c9d2819b270904160e38bd30732539c58e81050089071e9c48b1d257604163488bf6804b178c01241018e0e189a043c1130999016611084291ffd01560a5821b00aa0b84480863b273500de091800586520e64002843d055100169d98329064a11ec1cc8323000a1d1c0e3874d255e0502002c32506520c8c18c847b006e116c1838087048201641b3800480bb10c4a5b82ae80b31ee418c83990782058411f842b103a050402c8321248e51bc05a810b04e9016618c81610732116c40e8141085608fc3dc808700b20e7c1f783010222017446e88c1261a0aac1ba828b255e1db43a484f11155016618c8161073220740a0842b047e1ee404383c1070e0cdc1fa88dd11722304144930d055602241ba828b255e19fc3b6805908421f540808349003e04140e485a10c420bac39b855f25021daa167c66f0d8d0906192832908f609040b0830f073220740a0880f102219ec33f835d06ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee0d3839f01760174002832102c2140c1ae80d104920502068c32102a6001402e80bb034e0d3c1cf816104020ce4216845503a2200422f869910360c643ed87e50fbe080c36680b501b610e43c2832b01a2048c169828b072d080e44288e3053e08c2100c323073e0584281835d06720d3c22a81d104920504400881d01f21e141878123244e4aaa0d3d26b017702ec0d3816107be0c620d3c3c100ba117c4fd40bb805602ec0b0805d086e00140a9834f0632069c1cf8c7d0fba055c44a88e705e600da0d3c4fd00b902ee015805d000a054c1a7832101760504337881d01f2069c14e8300834f0d3c015912d073e1e0c1f781a70f0a048a0d3c30f00560d3c16c80e301ea0bac26384b7206502ee002832102a60d3c02e843d225a0e7c799803725fe0c0202ec0050642033c02e802b1056208409080f901760dac0498161062a0d7202ec0cf24d60484402882b00b900160a98243034e08040a080bb0f1a001201bc123006e4de2002c30f06320e7c1a794df25a200dc002825f01c6521407a902c8403054c1a781a7073e2344121831904020fc40b082030463048c10fc81d0f0a03e2101c80104060c8ca0580da84030e7c18c820127120582100c485006e200410192ef0645069e0a988d104860fbc11881530486116446883ef069e0c8409181a7064610c41468eb9028219bc100843702c21ef4242830706320f7c11f88370ea249ac1ba802b061e03d42c080e306ba373c812420182a6090c79988d0834f054c121845911a20fbc9334153834e08040a9816f043e0c04378817b0056181c31690e8843f38b40d341e7904205020d3c153019e069c0bb830103ce04820d3c153019e20ac0d381208403054c31a80cf1042068641580ba82a70c841008153274e0c740d0881d01f210d40e8839f02c21e1409183190c66125c19141a1903a03e43bf93a70f0a11740ec843707e20fac1808755063208aca059385274a251c3cd83d10bb6233c9ff836f0341084e3dd88ef0c26222442287fe82a708040a08153257e0fc41f5835d06020e7c05d83190c261e3496893a7087a1174241890704ca4e1401b825f1c7645d20a9c14129be4e9c34e843d08ba076417d8153241e01ec1d2824f0d7d080622e82011d720502100c45d13f60c8440e80f9293e0c8c9d387db0f0a048c34e880103a205841009215270a0e7c0a38212840305843de8321103a03e4a4f83230d3a1e14402845d060204441f08773054a0dd433c84851aa638c43cb879d1211072631181c883ff1a44187407ba70a01ec9d240bb8282017602e80f9060207fc05d830104020fc451e4201864651341ba843d073e0584084842b06420cdc18c823f083e0d7433d94d310221d1c3dc94b911ba2304a4b8eeb024507fe02e8301034f0a2407c81a706ca19ec1ae95390f720c84067839f0402090c0ff86df02c1080622393a7127e547c36c41a782de0e7c07c81a706ba4afc0b083390646033c190842903a2113425f802b0fba147c1a7878505ca1e04091821f01ae0cdc3a387971c86092a0d3c321019e0e7c07c82010f721dfc0d386df0cd205820d3c77f0642090ca8f802b034e0ab40b042018646033c190816f073e11345038375066e1a140b08443101e1d6418c91650486069e22183430f0a0f4202ec0f9034e01740a0834f03cf033c763832103161bc41cf83cd0a824e949c2827b02c20fcc100405d8282069c0c580f900ba15041a741459e620a1a02ec0f9034e0174a26843d073e0dd4084816106420ce41e38111085a19b40f3888911b60d7c3dc953910220c8c33d86ed06b90176a26843d031652cc142805d073e048c191810902c20cdc1908339078e04440a28318850b0a1424b88d080bb4afc21e94b3289a0e7c1ba8123069e0d74092845d092e199419080d70bc612041918113017e0c1c1328319051a017412f87471f760ddca2c41a781f2069c0a08eeb070d0e560fd818b11a251bca78810906ee28f21c3c38703f6062c07a9485073e0f540918319061e097c071902b201e0fd41a18182870f052c1cf41a7873e05040d380f88403062c0ef81110a59069e3c280cf03160f0c22a81fb034e048c0ff816107e60ce421280551d4e08020ffd2bf06860d740ff802a8707053c482437b8162165a0bac17528350dc61f08bb084af4aac088940884630b6401b848482570fb4095419184ae06441184367832a3d4a1adc13f0b2e47ba1a4c2150a99096e12d8e16868303e41a08d271a890d063a6874b1a490cde1ba80bf06410c5e14c883486070ef4176c77b00ae4832174c0bf17010b864108bc885971acc00342afa0d61ae2152c7d3027e03a4978907c853746548cc84d51f110a26a6c80c084eb20ac2b1425d9e8a40b413c902884633e9c12b819109ae3e6a0c8c4e30321020e04183bf0462514a12bcfa123ca136c8e842539c3e25a2120c43f0bdd08de1c1833f07ed068695981a1279508b67b9812c844f168c3284207a0e607847f3418fa1523da40c7906283f3429c0c79060834306840d48f5083eb207407c41eba9e607ac26f84d11f3507ae7ca84d92365078e071945d1045045e324822c821b0f8498441058d2e185a07cc105181a03e45ab83991d8e2cec23584e5176204342dc82f917a6008c5ff8315055a08840f1410d80560e640828c0d0cea03e45ab869703b2) (ReplayFast.packedGroup 6 0x537427d802300aa0adc22e869b02125372011c2eb00de478c175806f0ce204ec5078ef10d2e1174041806900aa2cbc0118479011e39b408580db086e052471280df0bc5052622e81d903ee0dfa06dcba500aa2cbc041808f1cda0bac09d802302aa01a40888178811f0bac09d80d117c5008e175813b01a22f8c037813b0106015459786cd106a125c40e802280df01bc0418055165e087c047843705d604ec34b8069003211e4315817b01b501be04782eb02760344778845d03b2020c0348055165e31c46fe849103ca35ac05a8497059a381c6cd8d410e6e0f9c18890eb0146437c0a4806f2565023e175813b01a201a402a87d3040204fc047413b85d6024409d410d8222043209dc13b0106015459781a307362f8a0d1cba505d602440d18b4b00d22c4402a8b2f010606c410fc8ef17b506c6041806900aa2cbc6388dfd0eca044c24883ff07f635ac0d88bb7058a1a446fc41b1864e366c86383071b6637e20d1c4fd05d63f9422f8bb70ce22d2c034875323c606c4731802b0306055c853408385d602440d18b4b17c6020c5ec41b18f3a178a041c21f02762214904869125762edc955808309fa35ea0d1c13b010622140d182ea835b4ebc11a41a39de201547f281a3035a176c084c6bd0ab6125c08441ad9fca1f6c0348063141e14f406e8ef1028e00ac3038e9b17b1068e7f287db141e037477881470d2e19cc23c87530be6176c29e802b1d3636d421b84fd01b505e640e8c6e827701a458840838276222444082eb010602440bc40838276020c444888105d601a402a8b2f0cde20746378dff07c2181c421854d028e3bc4687417985d601a402a8b2f18e238043038843028e05347788d1082770bac349808300aa2cbc216888911b601a49358bb706720f24281817902760a1c1af8c6f18d6042c40e861f25d615a4939898118e104ee1758055165e140c09d4179976e01a402a8b2f00320a1c09dc7b90f7a27f48f18dfc81070bac09d91e300d200ac58880831112211417587bd07c2181c7f287db0ffd04ee175834b00d2015409f8201010620143e987bd20c9020e09d82eb06962224440806900aa068c100813f01061f4c047c92920c9020e1a5806900aa04fc175820113e227f421e83a3289a19d43b0875929fa1f5400c808f068e1ebc1f080830c5620d406b8fc30fe63ef2041c2eb087a27c43b086750eb2023c034944d00320e8c22c80830be605e2041c6930bce49d4041927a83470bac04881a282f306b40d88147011201a4a26801900aa20d406b817883470bac3388055165e22244408885241201a4638811107c2068c34b8ef11d261ae20d1cd110f0a08c209dc23f176e0ce402a8b2f085a0d2c44488db05d601a41e48503027608040d18dfc827708fc5db82eb0696222446d8881110a238c0348055165e19c4121801902220a1c70e87b913fa3804349920d05da0c0c09d86d304d9090ea26855702aa4bac688912f1c0108fe5db82eb1112236c44288e300d2015459785030f7a0a1c00c8c6b0aae05549758c21225e00aa034d389047e25f415b82eb02a2478c034824a847f0bac11f945b056e535c121834b00d2520c125c7d312521cdc88e423f848601a41758bb72906024402a8b2f00560ab46fd881d1bf901a6034940b16f501a61758055165e074414c80690652090c1a5823f056e25f417c815528b63bc448e802b062e035c5db814729c61f4c15683c90fba394c2958d96847f2d8c121829905d601545978427047e20d45ed8557299508fe12183df047e0bac034824b06960a6402a8fcd07de3f94a5d8d5701ae09547e3424b85320154349862311461af418b80d70f4a3f4a121d389174901a624283f1174a0bac24283ef176e0fc41e08055165e10c414c833900d208fc12182b70a06092c34991e302a2188c4518dfd125237dc3a882ce84973f943c294851aae4fd4974424385d6121414c805508ba055434b8e490d7a0c5c018406987de2edc1758055165e01a469e8503055a0adc4be8d3e80d319c4312891d23c6546c671912d1a7d015601f8bc708360baa01fc82b17c200fca5d82ea807f11b4175803f165e0b6c00c83e5049603e45c88069169609941218ba5084a01541638bb704f749ac015424388da0bac01f8b2f05b603e40348b4b048620845f18a2706f207bc5ed802b141a2eda132c24b17220bac07c830b16f60e8ca40403fa902092c5c8844f05d603e45eb81df048611b433a83a316f600fc18589590e8e0f6c40984431749097e41a8030849f0f9415a424b8f0a09220afc33302be0cd2121c2b705d611b412189af049252ec0344249905603e2121c2eb056e547c23682db00562cbca40945b176e11ac272891d174a0ab45ed4235846a1fe43f791f6846b47fc3f991f48463366c9558df88407173c3154021804201a2100c10b242208d20d3c14f079a17ea0d1d26513f9065e4788b4c82f33ee479d81951f6d054e37481a3032e05e201fcb2f178e2dec5eb803f1721049e32786b881bf037c1778c8f1cfd042641a8644820b13b42ac40db88ba055434b81d90ce63b7428c40d18d2e076433a8ef105f248bc4f881270d760b2c28581048177086c1108b20810312bca8a84ac80bb02043934037821200160d3839f000a054c1a7803702460c3c07a8319290a038c6ae403780ba02ec21b82d9006d)) (q (ReplayFast.packedGroup 6 0x35433a85750d2a103422484431016206c5968ba3289253f43448f13012e02d449c94e50a52498429e8bcb09d61a340acc1410a6104be027802b025e11242218447165a2e8c32d8b78825f0014027802b02b20cb4141846b171e2ed45a486a70ded013e002926b176a013c59680d9044e3b1c16b8b0f01f22d24234814b171e082c5e4812f1795082e2498004809f00149358bb50cea1a5402786c516f210c435c9463093e2c3c12f8b48809f001493580d50cea1a545e4804f274e2d2435c80050cea15d4311801901b60da401b8113042a438c2f8905c809f00149358bb501aa19d42ba87ad0416013c40987c9088e2e8c16e8b7884171eb43f28005068a19d434a820b0cb2173c35c40d5800a19d434a880d048a53c44088ba3165a1034223881b16f20354015926b0cbe2ed416e8bc881ab001433a8811088e2de434a840d103653c459682451746203434482ad017e2ed406a8bc883d74e149d393a5020e1aa20dfc1c5000a06fc3399474837f0714002945f035700140e29475057a00140e286bd07e219d433887d303561e6411a41ab838a06e415e83ef000a0bb49ab81bf0d7a155c32382f30cea00ac0f583f10ce21f4c7789235242242b46ab940b27ea504c3ce8031032e0a940d5826302cd07ae16383b103d50af60e280050d7a001434a82bd000a071423c855a858f441488b826f21f10af616380050372071417f93570d7a00ac3cc82bc85ff00140dc81c505db518c32385b52322542a166c82117dd0b1e16682c7059606e40e281bf05be0bb44d2830f166a0c0401482ff16410c3e0148201006e0c3c1589080861f07841588ff4861700a401b820184022d42184d08303c23fda180c30105623222180c2b104010bfe01b90b5246a426217cc21716c10bb600281c5037e19c490380050ce20b340e281bf009a480417642f3809a0bb425642ef85de085c9e742ef84021eec59e42ed8ce216c2175d157229609bc8a242e58d7a0012169c0050b6a518a093c649024d0b3e8c2918704de4622166c0050ce60714a3a42cb85b60012163c1b927090b164108b9e85472d841518b8e857b0f2c853402389d2008a15dc4e700450ade2708022856b14fc01142b18c1e008a157c4df00450aae27180228553181401142a58c06008a14ec5f700450a6e26d802285171364011428989ae008a142c4d5004509be269802284db134401142698976008a132c4b9004509860e882b082c31c940b0405184360142127c221049d069e11081a684a71e6c12941e38d22078a12fc2150c3904d609a82ba811f2b840474101874e0402113c0d906f106de0db822681b3539c06c41078bc2041a125c70125b90916155800484871394002423f807a2d62118c4dd0045088e29c86390a69087e9bb85690df108763088022828b085408884550296051431882fe828b0f840a282690fe20982027c813009e2032100cb35042e2f320ffcbb5042e2caa0fbcbcb042e2cca0f5c2452a25079e00c8625254507960f08b0083631a4c15741a38a8e008a0d0c66507710666189835083230f94491418583ae076405dc0bb1692085459640df81be008a0bcc737015505de111802282eb152c01141718cea00120b7cc55004505864a488ad060905261c88022828312dc011413ba09a446a099c607108504ae83e90ef033a3e3a091c8a30009048634b8004821305540024095941e025206fc29b196a3e1426c919281b717a42f6408b8116008a067c191004502ae0f5802280d7066401140378936008a002c06b006e036c180809502de033c01b806b067e001422081d72276119405580df02160ddc084834f0e76114498488210056050434192471d1a0d5415e811f098904260028ec7012a048206fc095019e037c00240ab812a033c00280ab01bf51bc0f340ab800a037c0a08ec701be050400280370266042c035846503ae110489d8301012a05bc067834f0e7611449849247005602ac3f4817481bf025410e40db8256001204ac06b08b200dc1f5800508821202037c5cb0c6e1722035c06b073e01bc3ed81210fba117ca77802a80df01ac0a0839f006e0014090881d024a03e41a79389061e0c0418c814b0f0a048c137882280d70014341839f006e01ac092921d257e216c1a7830106ba00ac1ca8a0c80d700dc002868300d64874180406b800a0e7c341806b1d8e0d3a035c0cf089a00dc002821b144e2b1c1ae810b03fe0b1201bc037019e01ac40281a1006e033c0bb806b006e001406081ee80d700dc0904051867211441ec842502e100de02880f92816014407c8037000a0c640378301024a0d3c935802b029a0c8c1878005024a0d3c3c2812308ae208c07183090e11014601b8005087605840eb878d012a0d7440e806f02820c04341806b295a49ac30994490e0a53f431487d50f161ec43a483a105e20c8c02884ff06310256154830f012a0dd42a1800506da0c0401b8125069e52b4a78926b0e0a1f0c015814d18da039c09140958f1a00dc22c8005087620740a086c509e20612047d24f018101be00294d5006d00fe30d8023807e008c5e340699c32025202ac5930d49008e1758023056e0344037806900aa2f8c031881d01f2055424b825e810710dc22e86971cd2283c77894b309fa15ea037c2eb00460adc22e869b29ba01bc27d847880df008c15b845d0d36) (q (ReplayFast.packedGroup 6 0x3340658037056203bc97887d32082412c0f3904e81df520c33a823d28c60e240158141207103ae05d8018819b07dc0718b27042e2e3a065c0b303f608040658217019a0d0c17340cd842e02cc0fb802b02ae07fc1b582e6819700142ab81fb016600a4100803703ee03d45968215161e032c1c4802b02ae05045da903907da4fea065c0b3165a085458780050aae07ec0148201006e03d4311834305de0ac48258205207502ce0fd800501ea155c0e9853d0cee39ac20d80c30be6006410d8bc917962e3c34880e309da115c0658441144e3944563931f179a042c05a80370cca14140d08e67124a224c32182090056052c05940cb800a106c2ab8bc9179613b45c780e3018600640fd80f50a7a0e2c5d18bd501962f3420480370f821f4c82040cba3c600ac0a681e28193052c0f140c1851e0fa418240b9a9ce04a2058c68d028201bc27680fc804352ec01040a9822e538204cc45f022e178a039c6710b46164c2d093dc80cf18949fd405b88360012016c005005a049402d93f10181016e016868100b625547d880c90789016e01680730d2e1a042068411266a39a4108805b0ace033480981730472143c03380f10195019e0b080ab02121cda02dc697081a08442208449266a00b49028681024a075c9b780ff0132019c2ab80cb017200543be80eb016202a40ad8b5d1d9a205402d81348173110409283f903ae00b43408697240a01cc224840d042211049b780ff0132019c2ab8e6905c6450c0cd812503e602e40af80ef01f1066e28588150996196402d92b900d5057e092802d00e64cd422080670aae08a439b91811cde1b92077c02701de096c5bc831b16b502e634b8e6922860c9a016c125017200140168677034902e6002819b0171032e092815e818f132418740b9818e001433b81f30032049403980211d8e4e9419a877907f20644114819f01722d7406540b98cee4e9403d869703ae03ac05c81ea833f1de490d819e841b0e541d040ef88de248a066c6770d2e03342b3850d01de03fc0b988550f6d056e7d8840d0d2e19dc6f8915503b2056c1bd8978826b08341674099a532166c09a407380e601d404f897322a901ce34b9359042201cc206809881970d8c1a09182818f0014222888d018e032c33b83c5a40611ac0ad43c3a392477413691e8865b0cb48f943bf976220ac6d8439f873e43d2054c0b1015214a21ded317250614a21ddc67100090e861d091be877307d40c743a78bba514a0c7c18f01f10e868e982851f450e7e7b2828522010e667b0828b21e50e5e40e8bf8872b0e54136828b1f2d0e568da82af1f39063e4158bd4808b1a44022411b823616a4368818f003a49ea11bc23707f10e4615790f88267430c0ca911a821b08540a6868f0c0e043408883e102661824201887f0fde44d21c3cfa9051647621bfc2a527950c5e18b91d51f4a0a148e0437988c22524702933086eb47a41578faa80771a4c92b803b2a150dbe7d591f3053647721b6cfab23920adc8f94369855e0aac8e243679d9e0e049d7873486cb4d5c1a8432d865a472218bc317236e0a2c7cc4317855e0c5a1afd1a51f220a2c8d0418f8da6129c279418d831e0d7c0ce818d1eb50d7e1b3905886bb23dc40d4355903a431c08b80f886a3443c87c826d220906b694381ad24f50d3e33b8004868f0504154806e868b074c2054337822e1212196c26f23b903563368a49235a0352189c019000a52ec189432b8306353c22e86971aa50c4e24a800483330c4c0cc8c42864f028c1934329803248144294027804e2c3a078c0a9021203c2193c737061d0c8e152802a86434124822826f20790c7618e8321056e0a6c81c928720790c8681d828520924a1c821431da86a25d4368927b20920a6c8224319a0023fec1378ff6861b006c01540ad815a0c32187c30f1ecd0c5e7cf826d1f490c4697d80aa852f0a5c14a41cf858e015c0e7430fa1f20a14882430d8a1a13ca180c1bf01450bfe0fb8b4e85e7155c00242dd8d263b32141c54301f1097600984b084a711b459882db0032086c5a64235800a20ac07c83a30599086648e81ea83e33eb48f5828b23bd043610a810c82af1a4414e856502ae05041f1934a82ab478c5f3411786560ca408b81f1172a2dcc12987970f3a046411a8b92823352ec0024117800a0cac194841b01223f945b882530f3a08640aa8a35022e03d411f8a13023108665c48bf9167a035c5f782b5017e3ff20f8c79b03e1045e00285570ce60cac051943f0d761af408b84a10c4a23843b192dc83e307c4402800506560ca4183841b08be3f943ce94bb0ea61af43388a1304320b74507828301c6046405194d10fa64bc482741198156046478a83ab04b90b767659405095a02aa11ac2b50ea247a210ccb5b16462d9414682b509da08d20f8c00506560ca420d82530f2e52ec5998b7f17ca07c410c4283800a2d345a0866b0ea20ad42768433051a08d45909009016a303a11ac7510cd608d447f80d4810f2d445ac8b4d1642021c5a041dd972e2c9c5a18b09172a2e7c333868f03b901a6230806884c71e3439b81a3048b05048e8423588625332103c20704ee4cca097c6950009035605f87510a0d025e3d6864a809f0014027802b025e2f243628b79012e3b1419682831c962d245c78bb501f20c345e54097825e2f24002804f0056) (ReplayFast.packedGroup 6 0x16c5988021169a05145dc842d021a09ea059c0050166520c5f340b381662ee4a6b83ef016e2fba059c0d117de02cc0fa40d1800a0544061802b055a2cc2010c00501b22f240688bef004207d206cc02104910216166800505ae03642348019172603bc1e69437241224040a18084820b00845a68029000a0414a728bee820b0b84059c45f016653a45be40b3800a106c59881170122117c3c28b9300422d3422b80290d2a0a3419b83c117de19bc21a8801000a1aec35e85e30ce217cc5d38be725e21902010c0050f0a2e4c23593a700421f6c59881d102122ee40598bc901a2045c24b8ef117de12142f18b7d028e20041e0852b174d02ce0028785172604245dc845300422cc40598019020a00ac0888154820b00140108b31085204245dc80b3003204140d38be6821300140108b31016600649d38785172649ac084802b179204142278be70223093c11a8d20820b00149d381051772024c5f782e10213045caa28ef0820b4e9c3ed87851726053c082894f11da21745b24105868e2f92059c1051792001405982cc820b0014059810516fa11ac159830d1662516c5dc802b08724e24a2a891d174e0f041508be6820b001423582b3061a2cc4a2d8bb9005604145e49389123a2e9c1568be6820b2fbc082882501f10416002945b177211342368299270a051c235923301ba0acc0158785274e520c9f58b930fb62f945f3828d0d1a0a742e340b38cea1a5c0ec821880df0e947f2833280b304645e483e10f7a181c097800500b22cb433b8021169200a435d40598cd60d240888b49274e1f6c5e584ed0d1a0ad40a08531126224cc443898712424954290839b229e01bc28081950575006e05e8b79016602f45bc801b0056041459280d517020424583822100b249ac5bb814b0a062d0407e8b74821305440024105817a2de4002801b01df00ac1138248817b001405e801b0056117c00280ef1702207407c841b24d63f9408b8785164a2ddc3ed8b73066e178c1e08b7506721b5c46b88e3053e2d6a077c0050036045206ad1e30009026608b8482803703545bc8005003603e4048881d1711006e06a8b79003602645ba40d5816603540778b7481fb11ac12140ef8886001433a882b01f21dfc4c28b410052539206ac46d000a0f6c0778b0705b62c9406a8b77055a1f7419c8b810a3e24745a040ef90422e2400280ef01fa0e0c0f68b7681fb03bc00288eb113250dc5a08021049103be30383db164a03541108b770fba053c0e3401b800a006c05ec0911711006e05e8b0700362c94002881d01f2520c19b8b8107de0ab45bb40bd81de00140788b89103a03e420d8fe50f0a2c943ed8b73017a2ddc1439011052103c6048800481df00143dc87bd13fa2e2205ec3e10c0e00140488fe5171219bc1a480bd16810356592800507b603545838607022208847bc8b41030e1f6c17e81c681ab0014a2d8b41042e208418a8b891702024c12440cd964a181c0028b7d0cda1a5423280cd007a0244121818716f2064436587db04420d240e3872b032d03360668b7509fa20845bc40cd964a2df43368607000a0f84410834916f2065c7f280bd9de20eb405bc33703e902c631182ec80a32eec0718b8c808b0aa410e802b0d26478ca438b34807b2fbc59e80bf171100a63c280050aae1a54014803d0cee106c0618019008a39ac5e58b9500a207bc058405197ca00640fd8bbb029602dc74580511752289c7288bf1006e427a05bc1d70306176c003881b023a35c2022c029019a114405b804525561e4405e40b7819a00f400285570a7a225c42380b7172613b406a802b044e0b1206ac69102b102de44a9255019a062c01e8029000a155c06a80ef016e00aa077c22705990356014853d02090336002803d083600a42ab853d171e04145e440bd805649ac5c640b783f616e4154814d02820e24850806f076e060a059c821171102c64108bf8807b14f40028557005202c401e80b7017a02cc01840bd800a0e8c05e80cb858a2e3a05ec005074614f42ab8029016e04149a940b797ca2f245c99535010b08d45be403d805200142ab853d022e1e6401e833728160fbc0189485037e18bc05880b316c900f601e80051fca1f6c04880290aae07ec29e8019010a00ac15481dd08ae0b2405b40858a7a00142ab8029003200f422f8117012249ac2f18084816f2f9c0828bf0810b02c405b87a1020a2e5c5c58503171900f622f81170bc614f40028557005202c40488085007a03bc05e84ed020a0354a058b72817b2ea45ca845704c2502c5bf4085a816021205bcbe5174e2e4c12b8bee810b14f40028557005202c4338877f0f06045c7f280910d2a00c4365842d01662f945c989c917de2df4955855908ae0a34400866f03d202dc05e889709d613bc1a28085108e1dd4087833d0676088c01586ef026d02ce3b880bf020a2dfa058cb31164e04145994029800a155c29e80b3005202447f2811708be502c3cc80310f2a1f6c2f180cb0ce2478ca419475005600642f98215029a2cc45938b33142a02c2065c557066e045c0fd80f50a7a032c10a801907de52140df92f10fa603340778771017e1cb2077cbe501c62e4a066c41d206222c482840cb96622c9c5998a15167a2c9459a80370cca1a4427687510a6d00a605981fb000a155c07594830402062c07a802903ee)))) (q (q (ReplayFast.packedGroup 6 0x20412d91c90e3e0e1481f9425216e04e48df836902b24dc487d819500e1020609c800100264724a0a942514f646fc0f9836880270f5c094811b01020054009927b13661b44255859903bd07ce0888195003104e67cb8fab0e021c7c0828139095d04160708701000250549438129002612c408e81f30a12041212fc0e10a120e9a08dc11b2549095e9408257098d0976088811502b24a0412bc6d104b9081e94084c7003e4eea0dbc2572391065685b90fb032a3e5a07fc20704a100fe01f818b23ee478418f8faf050a0a2c8e691ed01de003c0ca819d218a42540db85a300ae03fc112897884b70bcc39b407d8e361cf4125807c84b30eec0928f2284af47741428faa818349d4060416f861e11d40b7400b895612b436a86d3002e15cc005425382520eec949400b824a03bc00a801309e6002c32c423d8caa08f2125c1ab28a108f62ca896e846b15b43154207802a52ba02ccbd500b22e8a0fdd1eb239609b48ef41cfa27208420e5c24505fd06c60ec9371042201fc65084670986174a0b1c1631ecd061e03b919c810b2c8c6e4808482c7445c15b90f8819f4a8c25589a5095a1b4409c80ce81db0ad4010409b82520eec04d406f846a01ba05dc0bb10a5021617c8ce080f308f48464077a34e09bc8cb404d82220b940e8804981c2156a023c1110092011c1724049822204a403a807903f6191c0844047809a01dc0df8111013a01240c381cb008e021483b885720f1021604285e52326466c0e7919c810b021442b81b0810b450c8ce4047822206fc04e80490396011c09a926b0096013403b808524ae179442b80ed02c6092c10387f704ee324c64b838f0afe47da103c253040e1bea129c73916d207842bf9000849704d487c91cd061245bc1c78b2a82c74254839838f04ee2d7a076c1351fbe41b43fb80ed03c2433a076d157228a15fc8ae838f196d02160df8049030e011c935804b009a01dc0948111010a26640768163229241a40e7c57f16a200a439b4163822201dc024926b010a26640b1907104ee42141588b6882c704a408881bf009a01dc023804b009249ac042899901da058c869910304ee092a0b1c353025204440df804d00ee011c025804924d602144cc80ed039e058c0f08ff9049715fc5b441cf84ee0a042d3916282c706fc0248047026a012c0948111192206841b340ed826a43cc83f8ff3228245b40f0835304ee2cac648838f03420e0481a91b8810b06fc0248047026a49ac02680770222073c8d991d7210e3fec2bf81e1192e0f4c65b4077825204441dd85690e1e1c4c04e404d82520444026870f10f50136a1e824b0b66452c02684990b6606fc042404d849604a42d9804d220a49ac1269405013a058c076904500ee42e40fe883122e1093e24488af04cd08d611a8289046246ca11ac2352379093600a801d013908f6841826f210d08e68d587fd23e908d613791d0844f0c1c12680b68347068c07c4223804203e42a18bca844303e4412818e83ef15a40fb403baa3e0dcc09883ed07e206fc0ab811100761cdc3c2821b05ca09cc9468f70807704441b9837707da06fc0e8864700764f2c3fc87b484370ac4100406fa386479413691d6800b01bc0024045808a001210cd483000902e605c8004842f496c0024213a76e00120e4c1c9000900ee01d800480cf019c002407380e60012104c2970009030e0618004840b0bb400241ffa93200120fdd50b000907de9d8800483e70b7400241ed865600120f4d4750009079e251800483c7079c002408381060012093c127000906c60d8800481030204002406580ca00120efc303000907761ad800483a70b5c00241d1a8c600120e3d38d000906ae14a8004834f102400241a586c20012052c0a5000906867df8004833f08f4002419b844e00120c8c5a50009061e52f800482eb3f940024031806200120b9d20d00090586908800482bf3bc4002415b830e00120acca6d0009055ea73800482ab5394002415193e200120a2c7530009050e1d18004815f02bc0024137943a001209ad155000904a63498004824b1ac4002411d8c3e001208ac625000904463118004821b1aec00241098d720012082c6b5000903be359800481c319cc00240bf817e2cb2031c0630009036606c80208023004400240d982ea03e2068c037004102de00d80e101f102c60588004810f52240024085a33a092c8c9405183ea077c0108117010a02dc028845d092e178c00d80e925e21dca028c085016e00640ef8051042a502c0434051800a3f943c287db01ea01445a38b5107aa084a028c785086a0144068814b177a2eec15c8b8c80a3077c07492f10fa604fc80580d9028a014206ccba104be2eaa068c0051fca1f6c3c281171fd60f044f78bbd17e22e5c5b48259255502de0028671004202ce002869501221aea042c021010a02460ef8005281600c405f801a810b001419b83f10356045c35e86230c4a4bc43e9839d062e514c7f24021800a02145e4809117de00845d3881d06aa03e40828bb881270fc419b408580422e9c042846504860b32042cbb9020a0922010c021169a00140598bc9010a085c129408581662f240108b4d000a024c59880851772119416b82cc8127024c5f383150a0600ac9358bb8812702cc5e4882117de02dc07c810501262ee205bc0b310562f22059c0b30032) (ReplayFast.packedGroup 6 0x4c41dd85690b5a0234094871524f601c40bb801d0cae0bcc99b837d0bb9002e08c8115001a004401a801700ae02842568015022200ac18689a900160bfc3ce80ed04890286088802b061a0454055812501de020417f830b028246ca040c1d903d5015e0888388802f00d40068111002e0c4419b81bd02be044418680ef006f00a401080b3164100d6088803501520ec40ba4035822250540c581e3002200341868115005600d453d8081037a4e1417f8021040203b40a08036806b29ec0aa401f80ae443a008c00d022a044400881592502505410380a10db6007475b812501de0bcc8af40118022003408a800b02324a8c02b879d221d002e08a800a802f045408b800b801604641ce4011801a0c3c3cc8035073d0036006879d0f2a0bcc00b8111022a03bc092830d005203cc3bf803105a20a4c0da804b0022093404e84f3003e288c32c403185e600c200bc111001a0bcc18682de801f08fc4108b48801b005c0aa81c5066e04441868115023203cc4d280ed25f60bfc1a8800d0fea1fec0079035221209b487e401782aa04440e2802b038206ec1868115023203cc4d280e5002e4bec08c833701a2050417f92f12225005e1c0941727720ed400b83b10199039608c833700564ebc13580d102820bfc87383510fea40d400740cd819a42ca068d101061646ba066c7fb0fea47c200bc0170ff607ea050c11104ba505402a4083881a0042040c0ab01be1fec1ee831680ff01843fd81f080e70a0c010406580ca0c3202bcf670516441202ac0551ecd00de01b91ae80a7014c02b813480e338cc79482b71e1901867c5919d0516468a02cc0390c5500fe6008113167900e601c81150146020404180ab007e01649d29385274e08a4038940100c101c63ce82fb06650186737816f16c1016601f8039022a028c0418081015601fc08e802b00e602ec0c88a2707f215f403080290b560162030c0a300e100fe05081750fb60454189808100c200fc4de40a180b605d408a811d0626020c03f80810056028c04c808b07ce3e2c7cd886902823d640a68b4e81332cfc10a8b228107047497d407180e23e2a039c07f022a0c4c03980ba80ff020408e8039022a028c03f408187761cdc3cc814480ff4bec1874073822a006408c80f90626064413a406188be02540978e69042207640ba8115023a08bc1d681d5086e178c748805e807f057c08a811d066e020c264822f007d01561c8910e8073018408a811d00720c4c2d180a3024a015417985130e6e07640ed81c32592060202ac115014600e408e85a10b4605849118055024a164c1dd855b005253a404c84130cb200c40be80948063065c01840558626116422e93d707ea060c0a940398b46164c2d08115014604741dd802b00c2049403f80730032488c02a83f907ee08dc51393d70482104c06b80390cb203fc00180811eba3cf415380cc810303ac0e783ad002101ce030807f024a045405182f30a261cdc0388e3280ab018403f8125023a00ac2d185930b42045405183bb0032488c03981530afa04ac04086590992156c07f8003100e01547b68f4d1f0e0d641384081830a3a9203fc1250b2616841dd8981042620441288413002a52bc32c4071825a022c25e406d825e0d7201cc08b00722d82030c115023a018a02ac08b00b200e64108b70802f005c8d14035873209b41578f62802f465c136919c801b438c13690e480131c049f393f506bd000e00680030012083400b92a301c24e8c0298034802f00e4004801705160a6c8f3811d00560504001820d001a1ea484581152222067458a4039802e00340018009041a474c15583870f5204548449107033a078c58a81190345005e00b80031f3a00247d18289070e003410680010072014c9d18055025e147201cc01701c2002401ace470219005e0018009041a003495183bb0289003600480031f5647a414591dc8013000c000800d28ae0dbc0db80350012005c00c40098002002484880352236145c9b7803903ca400a01cc111005647740a0900303c22cca004c0ef024a50e402b85a30a2e142479a86590daa002408181110ae500d688d80ef024a00040c5819d212250e42d185170a12002432c401781de04940888115095612b436a86d3002a005c27985730cb1002e1798111022a08940054033961e054458f400da8ae3eaa004c057020625e4a0e4003801a1264001836d00663eac26481332186446c01c80ef024a126493a8a13036245e4004871704fa46343ce855b006a2c0c09d807f077900d60e892fa8067000c1ba800c8007515ca0a80d5025216e4a12928724ea1c7c00682e5021a284c0ac834f01c200247738033055e45cc85d908b0726028413c87350e06000a019cf69001a3e8c1188fa910ee3d6c01983e91e8d00ce06e81fd26e203445a8400d810204e493a8071020a00cc030827f287a0034072817325f500ce93a91790002046c12e84c91426430c004839300da22bc459928b26aa00d42dc81290b9a04740ae851d287a424480191590d9200cc37786d1048e49ec1a58554806b046c509800924ea45e426490c300da22d49b582570b4600d4848411ba4ea45e4070800123e60aac8f4850904be002408d8f37005616fc861411b800216e409486590bbe430c1c9806d11664d540ae87f1212250cc8fd410580e204140404071a392)) (q (ReplayFast.packedGroup 6 0x20ac40e804f17a9008e00d802b05960bfc00580f925f6098a008c023002204847da4011816200b4070803100520044058800b1032008c39b81c50382045400d8eb721d6418401b90df01f202dc238881d0d8a2f5201bd0eb0036002c17b82f1066a1b1409686fb091e0b0c15f87d7223601b488e880706ae0efa014c029005900c60d58022805b00c4058802b00160b9408a803b134a4d5c39b80c30036002c1a881cb03460bfa011d385006e0eec070802d007203bc4d280228073002c01b804905c900b60588037005a0b940058048805b03841dd800b01de26940164037a70a002c0588737006e006c0058333057a43ac86f8471054500de09781090023006c01580c3228e0042011c00b01b2030c00d830b0e6e46f2008c011003600ac06181150402159400581c50be60224097810d0a7a008c48f89450e6e467423987f50b861a3c3468d06805b00b439b8364805b1cdc02a401b803600b400594a328a9006e005802d07de006c0e3402d80360c34078802c806b04942858658805b009422d802d022a006c01c84f5008a51aca6887d3006e38b41f7803506f205ac023940f0382014a01bc02d008a045422d94d10fa651ac01c84f5004a00dc0af804d038250fc029d23525e24474236818b200a424c1d7904e809b00b408a801b25f6011e3e980e1009a194c3a280470a2e08ec00192f122b6401415380bc808f1f4c9788046809b04943e992f101c2011c2848f2f0cb100de016811508b60114a6887d328d60494012801b037606f42648481082605d401b805d1aae062412a8f351ee6059c023d1df23960a147d64045807200ee07081448073116c01681150016156c01c8439064a48f414782d5018206fc0bc4039801600b400d81150ef2156c90d800326ae269439b83c2806f04bc22d802d05f6130201ac40f1ced00c6005855a805b002c172855b005303840f4402580161cda00dc00b0099005600d8015022e004c005845f0c5649ac012401b8072004a00ad353000e0552009c00705c9003e2ad8007801e11ac00a800f02424e8400380ef00520bcc0ec817d00261962003c015001e0bcc0038094802b0bcc0078015005a00c409080890212006c24e806a80370eec09081a100160064010808b01121984383801b00061d445b8402d801e04840d0802900160bcc00c801503b2042409381dd07761f4c07492f120ca06a48474029805a003a00ac00f005a1e7400a849d001d0056007803100520bcc01a8037095a00544d44037877607a201ac00b014601aa018c2f314f500a6007812103b2002c07780350cb200dc014820f00724ae2014c0ef001e04840ec80350cb200c4009c00b006e00a4007812105e6006400980390c564ae40bd8fb507ee3b2c09e8152806f15bc2b5862a806b003c179817d274900c600782f3012a00c4003c17d000d00c6010845d0bc6125c06b812103b2002c00c8109024e0eec0ee80e901463d3c79d821d05d20112003c00f02be076400580ef000e0162014c5710469003e3c2800e8027002c051400f801e00a4009805b1691004e014846d0b562d3c007800b05e600640a1816503de066c9d4802b0712060c4a18148801f00a401882f30042002c00c8b43164200d45a4844f001e050c00d93a90f0d003e01a800f002500d61798047004100c617980210016014a009c2f300160084029803501ea0bcc0098fb301a64a1c80e40139caa0bcc00990150062008201ac2f3001600d4911803700ae02ec01d4057816a0bcc08b8029032e1e54168403b806a03d400582f3202e00ec015814100522d3a01dd01700763d0480e829b2546047480d403b934a047404d4037806a03d400582f3003200dc01d80d3044a0ea48b386d3015a0964129831d00560aa47a1403b801600647d98f390116026201bc2f3001639644d28fb3077600dc0754035806a03d4179800b004200ec029c0eb0052011e0488b2080773ecc80b90151cb20a147a0403581ea0bcc0058021007602ec01a403b85e6045c014819705e6002c01080351e4a03aa01ad0150063140480e879f203d00be0458b3e803b05c40418812801b19ac3328c008017002c006401182820bfa006c0110f3200341c4800d0056007400882f300620044017878501ea0c84014800d061a2c841798137047e00844108091169100c610c89a4805f0044179802102420684716801d001a4e9c9d282190f2a02944d2912b005e0cb418c8501054a471a00ec01105e601ac00e89a904321a8200ec01105e601ac911800d005600c400e815b0f0a52141bf4031801a004401582f300d6488c00e878506fe0eac152879d27e500760088029167d005e01080bf16f1004600582e4801b04a40888123001a00440eb834f00ca023c05c81a700a64a9c1294011801a044406a89a5254a005c0088087005200c200bc11102d10046080879d019d003608881290342003400b93af0fa6004408880352a3e024c008808705e60034088801c806b058c38a82c6803b055c10d830b2385005e00b8011022201ac0068163003a05b426781ac803b04440e88647069a030c16981c9039a1ca493d936107e200ec0424017802204440238205037201dc3fd823880231e64043400d822207dc09883bb0ad216b4094800d043e12fc4b3400d822204a400881a1001900460fb81ff013e01aa006c11103ee) (q (ReplayFast.packedGroup 6 0x5154014801127a2387c0e3832f0bb200043a58b5901922e7a000c007003200049ff94c91936034c0bf8973031900460038003001203c400d805b001e10dca2a845f0bc60064a3582f124361de406b800100224ffc01f803d1f81003e003800900b603c400d80f925e203a43e9813f20ca20740188b3c801b000c010800901e2002c006800509da016c0ba801b00321fa427e802b0d1a4bc407487d3027e3a1c7429065131a00b45a8400b8776003c0a24005801205d43ed8003003600640af8147001624cc92a80050fd20d1c0154005801624cc92a893111b2002402d80f10006006c00c800500260354978801100522ecc1438b3c802704bc0af8147000602540be81750fb603c422f801b00561edc34683bb294a0044600400b800e0024001809501ba057c0ba802101f2153c346802b0bb6003c1724005800e01ec0af809503b2117c00d84370bc63b74a2a805f065e4ca40028c9a8013001c1dc802f009e2f34004802f009e2f340c88007005e2f2c001822301f2002c009801701ae003c011400b805e2cb40018b4900160074075400b800e00bc0278bcd257e2e8c001802101f218648968b79015e2ed2001c0070492000c93580e1004a07a2001c00b0005004600381f4801704bc0708109004a001c09785f301f200540ba87db00b603c400d87df023a00cc40e801116b22f146008b3d08aa052c10a800a802b05d400d80e103b2057c0f38145099e176c0f68027002a007a001c00700062cb410583b88007001c01a802b006e2d245da84550006060c587814f042a145444a888101b63874303810b035e1cdc0fc4037800e04bc0ec8003006a03841dc93a7009e1b8c3918d57179a15e4087850b00c500d601b8007023a00d201bc007026e0ee2001c12f01c2000a01acbcd009e0ee2018cb59042a2c7a017c007049100163cb8004802b1e1439b401382e232e2005c11307f9002606a802a8007000c08440078f0a00440038015005e002c9d380a30fb6004c01285d724d60fdc018800901bd00be003802f05c900560098015005f045c242800b045605d401287e922a50056003800b002a02ec1a78144802b03d400a8007001604640aa80a3003203b480c8f65005e038c06540278a1203bc09280030a26080c32c401d800604da008c011000604dc008801b003a0ee2008c01d002249ac3fa802701f2006440e8737006a0104200811f042e1b140cc865f0662463a01ac0f1163d009e00e801124d60f9c1ea802701e200d2014cb2b00a22f12013c01124d6036a00ec01124d6002c01380da802300a4008801d00360c4c07883e707aa00d6698881d1a65007600880db002200a43fe87fb0fea000c00e81ab0412355c96391f4803b000c1dc8035003a47dc37e807c806b000c3718d57006a025c8fa40358e3a1e2a008c0290ffa00d401d80110772000c057833118721cdc8c440118076004401c803508ca00a401b80af03a602ec1988c390e6e437a01dc011006a15f40ad87e101ce00d423280290ffa1fec01d81a5077100ee001803b0dfe010a01dc003066a02dc8c44011806a056c3f0846500521ff43fd83c104860cfc01d8003008a011c02480e700d205ac938804b23ea4ef4008404b80061bfc11383352315012619982a323164eb48c4404788ca090c1104045843200ea021c335016e462a01dc029006a1194121803a807300d40148e2d007203f401dc4bd07ca03e440e8bd4807338b401a803907c20f6c5874039806a00a45d8882b174500de01484bd07ca0f841b8881d1b6100d6014801b062603c41f084fd176220745d940298016001c031402787820cda00fc025002300ac16382a50076007c0148035000e42340088313004e00640f38328802300a403581bf030e11bc0088075061a006c59681e1281e0c6200fc01f00d500a6012806b0602061c014801f803e028a014c035007200ac0128037000e0f0403c832323ae470c134826500860bac02288a110ca03dc0128035007200ac8eb814104d201ac01b800706660b64014819305ea0c648a683208053475c014890f22e9010e8e1804300d6505c025917506660cd4663809d04660b64160832100ea0c6405390bd01f60e34127404586a63b5414c833480770c7c0354039804a01ac00d80a2806f00941674035804a01ba019c46d103a00cc58f876d018900c606d83f700c100b610a8b348053061c175827722ea45c4137916e804b000c02c40238f1a1cdc7fe401f83660042001c025006205c4001802d0052043409084c90046007a014c0250062000c0168115022200dc01c80c7006a00a201cc12502e208ec4c08509047a084a01ac111022a000c01880371c5a4e9c0ec8171020e355c3718035012e084a01bc125004a000c0188171005a045425280c7010200a2018c03100060ecc0ad805c80630454018943d004a006c00181bd005a002c1164031804a00c409280ef006e000c0de802d0036002c187802903b238b49d2846b0b3e146417d8e6f025900c601d800b0e6e00dc00181bd005a04540558067006100de264800280631f4c03f4003804a044497d8037006200b408a801b00160c3c11d8003033e00e488e8807031d00e638587cf24ba092a01bd385005100c60168115022200c400f825700a900c69c28022805b06ec00840238222008a014c01b05960454100800b01f2) (ReplayFast.packedGroup 1 0xe002407c80f1072e001c0028003004213b4039800902ea1c8c02d80f108be006c00c80f90016003400784370bc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34640 : (runProg 6 (evenMask 217) (s34640,get4 s34640 0) p34640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [12] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h52 h60 h64 h72 h80 h84 h100 h103 h119 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3115 29) 45),(R Z7016 u52 52),(R u1 Z3 1)⟩,⟨Z745,Z4095,Z7846,Z745⟩,⟨(R u29 Z1472 29),(R (R Z4887 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2249,(R Z5777 u100 100),Z2249,Z2249⟩⟩,⟨⟨(R u65 Z128 65),Z3434,Z7250,(R u65 Z128 65)⟩,⟨Z1000,Z4364,Z1000,Z1000⟩,⟨(R (R Z1655 u80 80) u128 128),Z5059,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2364 109),(R Z6210 u52 52),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3614,(R Z7453 u80 80),(R u65 Z440 65)⟩,⟨(R u119 Z1190 119),(R (R Z4733 u8 8) u72 72),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1943,Z5256,Z1943,Z1943⟩,⟨(R u113 Z2551 113),Z6514,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z560,Z3866,(R Z7637 u52 52),Z560⟩,⟨Z1357,(R (R Z4806 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2152,Z5517,Z2152,Z2152⟩,⟨(R u119 Z2817 119),(R Z6823 u52 52),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 (R u60 Z3277 60) 64),(R Z7080 u80 80),(R u65 Z26 65)⟩,⟨Z789,(R Z4151 u100 100),Z789,Z789⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z4927 u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2272,(R Z5970 u80 80),Z2272,Z2272⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3488,(R Z7298 u80 80),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1107,Z4451,Z1107,Z1107⟩,⟨Z1735,Z5096,Z1735,Z1735⟩,⟨(R u64 Z2445 64),(R Z6298 u80 80),(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z486,Z3654,(R Z7481 u80 80),Z486⟩,⟨(R Z1226 u8 8),(R (R Z4751 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1971,(R Z5316 u84 84),Z1971,Z1971⟩,⟨(R u113 Z2605 113),Z6602,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z578,(R (R Z3982 u8 8) u72 72),Z7703,Z578⟩,⟨Z1389,(R (R Z4826 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2176,Z5557,Z2176,Z2176⟩,⟨Z2879,(R Z6857 u52 52),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,Z7134,(R u1 Z43 1)⟩,⟨Z904,Z4202,Z904,Z904⟩,⟨(R u93 Z1532 93),Z4967,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2308 45),Z6054,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3531,Z7381,(R Z268 u8 8)⟩,⟨Z1133,Z4540,Z1133,Z1133⟩,⟨Z1787,Z5142,Z1787,Z1787⟩,⟨(R u49 Z2490 49),Z6350,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z509,Z3713,Z7522,Z509⟩,⟨(R u93 Z1286 93),(R (R Z4769 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2032,(R (R Z5380 u84 84) u100 100),Z2032,Z2032⟩,⟨(R u113 Z2714 113),(R Z6733 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z606,(R (R Z4007 u8 8) u72 72),Z7745,Z606⟩,⟨Z1413,(R (R Z4844 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2209,(R Z5630 u103 103),Z2209,Z2209⟩,⟨Z2965,Z6912,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3376,(R (R Z7196 u52 52) u80 80),(R u1 Z90 1)⟩,⟨Z957,(R Z4290 u84 84),Z957,Z957⟩,⟨(R u93 Z1590 93),Z5005,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2332 45),Z6122,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z316,Z3570,(R Z7432 u80 80),Z316⟩,⟨Z1160,(R Z4625 u103 103),Z1160,Z1160⟩,⟨Z1833,(R Z5197 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2514 113),Z6430,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z539,Z3758,Z7567,Z539⟩,⟨Z1333,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1333,Z1333⟩,⟨(R (R Z2082 u72 72) u100 100),Z5441,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2771,(R Z6783 u80 80),Z2771,Z2771⟩⟩,⟨⟨Z682,(R (R Z4032 u8 8) u72 72),(R Z7785 u52 52),Z682⟩,⟨(R u60 Z1429 60),(R (R (R Z4864 u8 8) u72 72) u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2231,(R Z5726 u103 103),Z2231,Z2231⟩,⟨(R u127 Z3038 127),Z6956,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3183,Z7029,(R u1 Z7 1)⟩,⟨Z750,Z4115,Z750,Z750⟩,⟨(R u29 Z1477 29),(R (R Z4894 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2253,Z5798,Z2253,Z2253⟩⟩,⟨⟨Z141,Z3454,Z7260,Z141⟩,⟨(R Z1015 u52 52),(R Z4392 u103 103),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5066,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2384 45),(R Z6234 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z455,Z3633,(R Z7458 u80 80),Z455⟩,⟨Z1202,(R (R Z4737 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1951,Z5262,Z1951,Z1951⟩,⟨(R u113 Z2555 113),Z6539,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z564,Z3875,(R Z7667 u52 52),Z564⟩,⟨Z1362,(R (R Z4811 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2158,Z5525,Z2158,Z2158⟩,⟨(R u127 (R u119 Z2831 119) 127),Z6831,(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 (R u60 Z3281 60) 64),(R Z7089 u52 52),(R u65 Z30 65)⟩,⟨(R Z798 u8 8),(R Z4159 u103 103),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u29 Z1503 29),(R Z4937 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2291 u124 124),Z5986,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3495,(R Z7302 u80 80),(R u65 Z221 65)⟩,⟨Z1116,(R Z4483 u103 103),Z1116,Z1116⟩,⟨Z1756,Z5111,Z1756,Z1756⟩,⟨Z2453,(R Z6309 u80 80),Z2453,Z2453⟩⟩,⟨⟨Z496,Z3674,Z7494,Z496⟩,⟨Z1236,(R (R Z4755 u8 8) u72 72),Z1236,Z1236⟩,⟨Z1975,(R Z5341 u84 84),Z1975,Z1975⟩,⟨(R u113 Z2615 113),(R Z6630 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z583,(R (R (R Z3988 u8 8) u72 72) u84 84),(R Z7718 u52 52),Z583⟩,⟨Z1394,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1394,Z1394⟩,⟨Z2180,Z5599,Z2180,Z2180⟩,⟨(R u49 Z2895 49),Z6864,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,(R Z7152 u52 52),(R u65 Z63 65)⟩,⟨Z908,Z4220,Z908,Z908⟩,⟨(R u93 Z1536 93),Z4975,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2315 109),Z6066,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z282,Z3539,(R Z7399 u80 80),Z282⟩,⟨Z1139,(R (R Z4559 u100 100) u103 103),Z1139,Z1139⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5150 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2495 49),Z6362,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z513,Z3719,Z7532,Z513⟩,⟨Z1304,(R (R Z4773 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2038,(R Z5399 u84 84),Z2038,Z2038⟩,⟨Z2744,Z6748,Z2744,Z2744⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4013 u8 8) u72 72),(R Z7754 u52 52),(R Z613 u80 80)⟩,⟨(R u60 Z1417 60),(R (R Z4850 u8 8) u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2213,(R Z5653 u100 100),Z2213,Z2213⟩,⟨Z2990,(R Z6933 u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,Z7206,(R u1 Z100 1)⟩,⟨Z979,(R Z4307 u84 84),Z979,Z979⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5010,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2336 45),Z6134,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z323 u8 8),Z3577,(R Z7437 u80 80),(R Z323 u8 8)⟩,⟨(R Z1171 u55 55),(R Z4643 u103 103),(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨(R Z1843 u52 52),Z5213,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2518 113),Z6458,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z545,Z3763,Z7575,Z545⟩,⟨Z1341,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1341,Z1341⟩,⟨(R u109 Z2110 109),(R Z5464 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2775,(R Z6788 u80 80),Z2775,Z2775⟩⟩,⟨⟨Z695,(R (R Z4042 u8 8) u72 72),(R Z7803 u52 52),Z695⟩,⟨Z1434,(R (R Z4870 u8 8) u72 72),Z1434,Z1434⟩,⟨Z2237,Z5734,Z2237,Z2237⟩,⟨(R u127 Z3044 127),Z6971,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3207 u125 125) u128 128),Z7065,(R u1 Z18 1)⟩,⟨(R Z773 u80 80),Z4130,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),Z4906,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2257,(R Z5833 u103 103),Z2257,Z2257⟩⟩,⟨⟨(R Z164 u8 8),Z3460,(R Z7278 u52 52),(R Z164 u8 8)⟩,⟨(R u93 Z1076 93),Z4415,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5075 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2397 45),Z6246,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z471,Z3641,(R Z7463 u80 80),Z471⟩,⟨Z1208,(R (R (R Z4741 u8 8) u72 72) u100 100),Z1208,Z1208⟩,⟨Z1960,(R Z5275 u100 100),Z1960,Z1960⟩,⟨Z2574,Z6550,Z2574,Z2574⟩⟩,⟨⟨Z568,Z3879,Z7680,Z568⟩,⟨Z1370,(R (R (R Z4816 u8 8) u72 72) u100 100),Z1370,Z1370⟩,⟨Z2162,Z5536,Z2162,Z2162⟩,⟨(R u64 Z2855 64),Z6837,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨Z35,Z3317,Z7115,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z4175,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),(R Z4943 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2297 45),Z6002,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3501,Z7334,(R u65 Z233 65)⟩,⟨Z1120,Z4507,Z1120,Z1120⟩,⟨(R Z1762 u100 100),(R Z5119 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2466,(R Z6314 u80 80),Z2466,Z2466⟩⟩,⟨⟨Z501,Z3682,Z7504,Z501⟩,⟨(R Z1251 u72 72),(R (R Z4759 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z1998 u55 55),(R Z5359 u84 84),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6678,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z591,(R (R Z3994 u8 8) u72 72),Z7734,Z591⟩,⟨Z1404,(R (R Z4834 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2185,Z5606,Z2185,Z2185⟩,⟨(R u113 Z2928 113),Z6876,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,Z7164,(R u65 Z67 65)⟩,⟨Z929,Z4235,Z929,Z929⟩,⟨(R u29 Z1556 29),(R Z4981 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),Z6090,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3546,(R Z7409 u80 80),(R Z294 u72 72)⟩,⟨Z1144,(R Z4591 u103 103),Z1144,Z1144⟩,⟨Z1819,Z5158,Z1819,Z1819⟩,⟨(R u113 Z2506 113),Z6382,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z524,Z3725,Z7541,Z524⟩,⟨Z1318,(R (R Z4777 u8 8) u72 72),Z1318,Z1318⟩,⟨(R Z2053 u8 8),Z5419,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2754,(R Z6758 u52 52),Z2754,Z2754⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z7770 u52 52),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1421,(R (R Z4854 u8 8) u72 72),Z1421,Z1421⟩,⟨Z2219,Z5659,Z2219,Z2219⟩,⟨(R Z2994 u124 124),(R Z6938 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3413,Z7218,(R u1 Z104 1)⟩,⟨(R Z986 u84 84),Z4327,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u64 Z1624 64),(R Z5019 u100 100),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2356 109),Z6170,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3586,(R Z7442 u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨(R u119 Z1178 119),Z4667,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u109 Z1906 109),Z5236,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2527 49),Z6474,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z550,Z3813,(R Z7599 u52 52),Z550⟩,⟨Z1345,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1345,Z1345⟩,⟨(R u109 Z2122 109),Z5488,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2780,Z6799,Z2780,Z2780⟩⟩,⟨⟨(R Z718 u80 80),(R Z4060 u84 84),Z7815,(R Z718 u80 80)⟩,⟨Z1451,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1451,Z1451⟩,⟨Z2241,Z5743,Z2241,Z2241⟩,⟨(R u60 Z3055 60),Z6987,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u119 Z3255 119) 127),(R Z7074 u80 80),(R u65 Z22 65)⟩,⟨Z781,Z4139,Z781,Z781⟩,⟨(R u93 Z1491 93),Z4917,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2261 60),Z5954,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3465,Z7285,(R (R Z188 u72 72) u84 84)⟩,⟨Z1095,(R Z4439 u103 103),Z1095,Z1095⟩,⟨Z1712,(R Z5083 u84 84),Z1712,Z1712⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6266,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z480,Z3647,(R Z7472 u80 80),Z480⟩,⟨Z1216,(R (R Z4745 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1965,(R Z5288 u103 103),Z1965,Z1965⟩,⟨(R u49 Z2591 49),(R Z6579 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z573,(R (R Z3976 u8 8) u72 72),Z7697,Z573⟩,⟨Z1383,(R (R Z4820 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2170,(R Z5547 u100 100),Z2170,Z2170⟩,⟨(R u119 Z2872 119),Z6845,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,Z7128,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4190 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z4957,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2303 45),Z6030,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z256,Z3512,(R Z7364 u52 52),Z256⟩,⟨Z1125,Z4527,Z1125,Z1125⟩,⟨Z1773,(R Z5138 u100 100),Z1773,Z1773⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6330 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z505,Z3707,Z7514,Z505⟩,⟨(R u29 Z1255 29),(R (R Z4763 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2002 u55 55),(R Z5371 u84 84),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6713,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z599,(R (R Z4002 u8 8) u72 72),Z7739,Z599⟩,⟨Z1409,(R (R Z4840 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2189,(R Z5615 u100 100),Z2189,Z2189⟩,⟨Z2946,(R Z6902 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,Z7183,(R u65 Z71 65)⟩,⟨(R Z933 u84 84),(R Z4256 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1580 93),Z4997,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6114,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z298,Z3564,(R Z7424 u80 80),Z298⟩,⟨Z1148,Z4608,Z1148,Z1148⟩,⟨Z1825,Z5179,Z1825,Z1825⟩,⟨(R u113 Z2510 113),Z6410,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z533,Z3738,(R Z7552 u52 52),Z533⟩,⟨Z1327,(R (R Z4782 u8 8) u72 72),Z1327,Z1327⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5435 u103 103),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2762,(R Z6773 u52 52),Z2762,Z2762⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4025 u8 8) u72 72),Z7777,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1425,(R (R (R (R Z4860 u8 8) u72 72) u100 100) u103 103),Z1425,Z1425⟩,⟨Z2224,Z5719,Z2224,Z2224⟩,⟨(R Z2998 u124 124),(R Z6944 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3424,(R Z7242 u52 52),(R u65 Z118 65)⟩,⟨Z992,(R Z4339 u103 103),Z992,Z992⟩,⟨Z1637,Z5036,Z1637,Z1637⟩,⟨(R u109 Z2360 109),Z6194,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3594,(R (R Z7447 u52 52) u80 80),(R Z352 u103 103)⟩,⟨(R u119 Z1183 119),Z4703,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨Z1931,Z5247,Z1931,Z1931⟩,⟨(R u49 Z2531 49),Z6498,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z556,Z3854,(R Z7618 u52 52),Z556⟩,⟨Z1353,(R (R Z4802 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2144,Z5510,Z2144,Z2144⟩,⟨Z2784,(R Z6812 u52 52),Z2784,Z2784⟩⟩,⟨⟨Z722,(R Z4082 u100 100),Z7825,Z722⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z4881 u8 8) u72 72) u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2245 60),(R (R Z5766 u100 100) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7002,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 (R u29 Z3124 29) 45),(R Z7022 u52 52),(R u1 Z4 1)⟩,⟨Z746,Z4099,Z746,Z746⟩,⟨(R u29 Z1473 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2250 60),(R Z5779 u100 100),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u65 Z129 65),Z3439,(R Z7251 u52 52),(R u65 Z129 65)⟩,⟨Z1001,Z4375,Z1001,Z1001⟩,⟨(R (R Z1656 u80 80) u128 128),Z5062,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2365 109),Z6214,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3615,(R Z7454 u80 80),(R u65 Z441 65)⟩,⟨(R u119 Z1193 119),(R (R Z4734 u8 8) u72 72),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1945,(R Z5258 u100 100),Z1945,Z1945⟩,⟨(R u113 Z2552 113),Z6534,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z561,Z3868,Z7638,Z561⟩,⟨Z1358,(R (R Z4807 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2154,Z5519,Z2154,Z2154⟩,⟨(R u127 (R u119 Z2818 119) 127),Z6826,(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3278 64),Z7082,(R u65 Z27 65)⟩,⟨Z790,(R Z4152 u100 100),Z790,Z790⟩,⟨Z1500,(R Z4929 u103 103),Z1500,Z1500⟩,⟨Z2275,Z5974,Z2275,Z2275⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3489,(R Z7299 u80 80),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1108,Z4454,Z1108,Z1108⟩,⟨Z1736,Z5103,Z1736,Z1736⟩,⟨(R u64 Z2447 64),(R Z6302 u80 80),(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z488,Z3656,(R Z7486 u80 80),Z488⟩,⟨(R Z1227 u8 8),(R (R (R Z4752 u8 8) u72 72) u84 84),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1972,(R (R Z5317 u84 84) u100 100),Z1972,Z1972⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6606 u52 52),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z579,(R (R Z3983 u8 8) u72 72),(R Z7706 u52 52),Z579⟩,⟨Z1390,(R (R Z4827 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2177,Z5568,Z2177,Z2177⟩,⟨Z2882,Z6858,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,Z7138,(R u1 Z44 1)⟩,⟨Z905,Z4211,Z905,Z905⟩,⟨(R u93 Z1533 93),Z4968,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2312 45),Z6055,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3533,(R Z7383 u52 52),(R Z269 u8 8)⟩,⟨Z1134,Z4547,Z1134,Z1134⟩,⟨Z1788,Z5144,Z1788,Z1788⟩,⟨(R u49 Z2491 49),Z6351,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z510,Z3715,Z7523,Z510⟩,⟨(R u93 Z1287 93),(R (R Z4770 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2033,(R Z5386 u84 84),Z2033,Z2033⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6741,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z607,(R (R Z4008 u8 8) u72 72),(R Z7748 u52 52),Z607⟩,⟨Z1414,(R (R Z4845 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2210,Z5633,Z2210,Z2210⟩,⟨Z2978,Z6915,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,(R Z7197 u80 80),(R u1 Z91 1)⟩,⟨Z959,(R Z4294 u84 84),Z959,Z959⟩,⟨(R u93 Z1591 93),Z5006,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2333 45),Z6126,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z320,Z3572,(R Z7434 u80 80),Z320⟩,⟨Z1165,(R Z4627 u103 103),Z1165,Z1165⟩,⟨Z1836,(R (R Z5198 u84 84) u100 100),Z1836,Z1836⟩,⟨(R u113 Z2515 113),Z6450,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z542,Z3759,Z7569,Z542⟩,⟨Z1335,(R (R (R (R Z4789 u8 8) u72 72) u84 84) u100 100),Z1335,Z1335⟩,⟨Z2083,Z5443,Z2083,Z2083⟩,⟨Z2772,(R Z6784 u80 80),Z2772,Z2772⟩⟩,⟨⟨Z692,(R (R Z4034 u8 8) u72 72),Z7789,Z692⟩,⟨(R u60 Z1431 60),(R (R (R Z4866 u8 8) u72 72) u100 100),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2232,(R Z5728 u103 103),Z2232,Z2232⟩,⟨Z3041,Z6960,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3202,Z7050,(R u1 Z8 1)⟩,⟨Z767,Z4123,Z767,Z767⟩,⟨(R u29 Z1483 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2254 60),Z5803,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z161,Z3455,Z7267,Z161⟩,⟨Z1042,Z4395,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5069,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2386 45),(R Z6235 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z459,Z3635,(R Z7459 u80 80),Z459⟩,⟨Z1203,(R (R Z4738 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1953,Z5264,Z1953,Z1953⟩,⟨(R u113 Z2556 113),Z6543,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z565,Z3876,Z7670,Z565⟩,⟨Z1365,(R (R Z4813 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2159,Z5533,Z2159,Z2159⟩,⟨(R u119 (R Z2836 u103 103) 119),(R Z6833 u52 52),(R u119 (R Z2836 u103 103) 119),(R u119 (R Z2836 u103 103) 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u60 Z3282 60) 64),Z7096,(R u65 Z31 65)⟩,⟨(R Z799 u8 8),Z4163,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u29 Z1505 29),(R Z4939 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2292 u100 100) u124 124),Z5990,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3496,(R Z7305 u80 80),(R u65 Z226 65)⟩,⟨Z1117,Z4487,Z1117,Z1117⟩,⟨(R Z1759 u100 100),Z5113,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u64 Z2454 64),(R Z6310 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z497,Z3675,(R Z7495 u52 52),Z497⟩,⟨Z1242,(R (R Z4756 u8 8) u72 72),Z1242,Z1242⟩,⟨Z1976,(R Z5345 u84 84),Z1976,Z1976⟩,⟨(R u113 Z2616 113),Z6634,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z585,(R (R Z3990 u8 8) u72 72),(R Z7720 u52 52),Z585⟩,⟨Z1395,(R (R Z4831 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2182,(R Z5600 u103 103),Z2182,Z2182⟩,⟨Z2916,(R Z6869 u52 52),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,Z7155,(R u65 Z64 65)⟩,⟨Z926,(R Z4223 u103 103),Z926,Z926⟩,⟨Z1553,Z4977,Z1553,Z1553⟩,⟨(R u109 Z2317 109),Z6070,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z290,Z3540,(R Z7400 u80 80),Z290⟩,⟨Z1140,(R Z4563 u100 100),Z1140,Z1140⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5151 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2497 49),Z6366,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z518,Z3721,(R Z7533 u52 52),Z518⟩,⟨Z1307,(R (R (R Z4774 u8 8) u72 72) u100 100),Z1307,Z1307⟩,⟨Z2042,(R Z5401 u84 84),Z2042,Z2042⟩,⟨Z2748,(R Z6749 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4014 u8 8) u72 72),(R Z7756 u52 52),(R Z614 u80 80)⟩,⟨Z1418,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1418,Z1418⟩,⟨Z2214,Z5654,Z2214,Z2214⟩,⟨Z2991,(R Z6934 u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,Z7207,(R u1 Z101 1)⟩,⟨(R Z983 u84 84),Z4314,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5014 u100 100),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2337 45),Z6138,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z340,Z3578,(R (R Z7438 u52 52) u80 80),Z340⟩,⟨(R Z1172 u55 55),Z4651,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1871,Z5222,Z1871,Z1871⟩,⟨(R u113 Z2519 113),Z6462,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z546,Z3765,(R Z7582 u52 52),Z546⟩,⟨Z1342,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1342,Z1342⟩,⟨(R u109 Z2115 109),(R Z5471 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2776,(R Z6791 u80 80),Z2776,Z2776⟩⟩,⟨⟨Z696,(R (R Z4043 u8 8) u72 72),(R Z7805 u52 52),Z696⟩,⟨Z1440,(R (R Z4871 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2238,Z5736,Z2238,Z2238⟩,⟨Z3045,(R Z6976 u52 52),Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3208 u125 125) u128 128),(R Z7069 u80 80),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),Z4132,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),Z4910,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2258 60),Z5845,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z165,Z3462,(R Z7280 u52 52),Z165⟩,⟨(R u93 Z1077 93),Z4416,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5076 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),Z6250,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z472,Z3642,(R Z7465 u80 80),Z472⟩,⟨Z1210,(R (R Z4742 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1961,Z5281,Z1961,Z1961⟩,⟨Z2575,Z6558,Z2575,Z2575⟩⟩,⟨⟨Z569,Z3881,Z7688,Z569⟩,⟨Z1380,(R (R Z4817 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2164,Z5538,Z2164,Z2164⟩,⟨(R u119 Z2867 119),Z6841,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,Z7119,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4176,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),Z4952,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),(R Z6006 u52 52),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z244,Z3503,Z7345,Z244⟩,⟨Z1121,Z4519,Z1121,Z1121⟩,⟨Z1763,Z5127,Z1763,Z1763⟩,⟨Z2472,(R Z6318 u80 80),Z2472,Z2472⟩⟩,⟨⟨Z502,Z3683,Z7505,Z502⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z4760 u8 8) u72 72) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1999,(R Z5361 u84 84),Z1999,Z1999⟩,⟨(R (R Z2677 u84 84) u100 100),Z6681,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z593,(R (R Z3996 u8 8) u72 72),(R Z7735 u52 52),Z593⟩,⟨Z1406,(R (R Z4836 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2186,(R Z5608 u100 100),Z2186,Z2186⟩,⟨(R u113 Z2933 113),(R Z6886 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,Z7165,(R u65 Z68 65)⟩,⟨(R Z930 u84 84),Z4239,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1564 29),Z4991,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),Z6091,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3547,(R Z7414 u80 80),(R Z295 u72 72)⟩,⟨Z1145,Z4595,Z1145,Z1145⟩,⟨Z1820,Z5161,Z1820,Z1820⟩,⟨(R u113 Z2507 113),Z6390,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z525,Z3733,Z7543,Z525⟩,⟨Z1321,(R (R Z4778 u8 8) u72 72),Z1321,Z1321⟩,⟨(R Z2055 u8 8),(R Z5423 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2755,Z6759,Z2755,Z2755⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4020 u8 8) u72 72) u103 103),Z7771,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1422 60),(R (R Z4855 u8 8) u72 72),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2220,(R Z5683 u103 103),Z2220,Z2220⟩,⟨(R Z2995 u124 124),(R (R Z6940 u52 52) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,(R Z7221 u52 52),(R u65 Z115 65)⟩,⟨Z988,Z4334,Z988,Z988⟩,⟨(R u64 Z1625 64),(R Z5021 u103 103),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2357 109),(R Z6174 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3589,(R Z7444 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1179,Z4679,Z1179,Z1179⟩,⟨(R Z1920 u103 103),(R Z5239 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2528 49),Z6482,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z551,Z3823,Z7607,Z551⟩,⟨Z1347,(R (R Z4799 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2133,Z5490,Z2133,Z2133⟩,⟨Z2781,(R Z6800 u52 52),Z2781,Z2781⟩⟩,⟨⟨(R Z719 u80 80),Z4067,(R Z7818 u52 52),(R Z719 u80 80)⟩,⟨(R Z1462 u124 124),(R (R (R Z4877 u8 8) u72 72) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6992,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7075 u80 80),(R u65 Z23 65)⟩,⟨Z783,Z4147,Z783,Z783⟩,⟨(R u93 Z1493 93),Z4923,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2262 60),Z5958,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3467,(R Z7295 u80 80),(R (R Z189 u72 72) u100 100)⟩,⟨Z1096,Z4443,Z1096,Z1096⟩,⟨Z1723,Z5089,Z1723,Z1723⟩,⟨(R u109 Z2421 109),(R Z6270 u52 52),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z481,Z3649,(R (R Z7474 u52 52) u80 80),Z481⟩,⟨Z1219,(R (R Z4746 u8 8) u72 72),Z1219,Z1219⟩,⟨Z1966,Z5294,Z1966,Z1966⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6582,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z574,(R (R Z3978 u8 8) u72 72),Z7698,Z574⟩,⟨Z1384,(R (R Z4821 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2171,(R Z5549 u100 100),Z2171,Z2171⟩,⟨(R u119 Z2873 119),(R Z6850 u52 52),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3323,Z7130,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4192 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),Z4960,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2304 45),Z6034,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z257,Z3527,Z7372,Z257⟩,⟨Z1128,Z4531,Z1128,Z1128⟩,⟨Z1774,Z5139,Z1774,Z1774⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6341 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z506,Z3708,(R Z7516 u52 52),Z506⟩,⟨(R u29 Z1260 29),(R (R Z4764 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2003 u55 55),(R (R Z5373 u84 84) u100 100),(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨Z2681,Z6714,Z2681,Z2681⟩⟩,⟨⟨Z600,(R (R Z4003 u8 8) u72 72),Z7741,Z600⟩,⟨Z1410,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1410,Z1410⟩,⟨Z2197,Z5618,Z2197,Z2197⟩,⟨(R u60 Z2958 60),Z6904,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨Z87,Z3372,(R Z7191 u80 80),Z87⟩,⟨Z934,(R Z4262 u84 84),Z934,Z934⟩,⟨(R u93 Z1581 93),(R Z5002 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2329,Z6115,Z2329,Z2329⟩⟩,⟨⟨(R Z299 u72 72),Z3566,(R Z7425 u80 80),(R Z299 u72 72)⟩,⟨Z1149,Z4615,Z1149,Z1149⟩,⟨Z1827,Z5188,Z1827,Z1827⟩,⟨(R u113 Z2511 113),Z6414,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z534,Z3739,(R Z7554 u52 52),Z534⟩,⟨Z1328,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1328,Z1328⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5436,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2764,Z6774,Z2764,Z2764⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4027 u8 8) u72 72),Z7779,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1426 60),(R (R (R Z4861 u8 8) u72 72) u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2225,Z5721,Z2225,Z2225⟩,⟨Z2999,Z6948,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3427,Z7243,(R u65 Z125 65)⟩,⟨Z994,(R Z4340 u103 103),Z994,Z994⟩,⟨Z1643,Z5043,Z1643,Z1643⟩,⟨(R u109 Z2361 109),Z6195,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3595,(R Z7448 u80 80),(R u1 Z408 1)⟩,⟨(R u119 Z1184 119),Z4714,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1936,Z5249,Z1936,Z1936⟩,⟨(R u49 Z2532 49),Z6501,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z557,Z3860,(R Z7620 u52 52),Z557⟩,⟨Z1354,(R (R (R Z4803 u8 8) u72 72) u100 100),Z1354,Z1354⟩,⟨Z2145,(R Z5511 u100 100),Z2145,Z2145⟩,⟨Z2785,Z6815,Z2785,Z2785⟩⟩,⟨⟨Z724,(R Z4084 u100 100),(R Z7834 u52 52),Z724⟩,⟨(R u29 Z1468 29),(R (R Z4883 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2246,(R Z5770 u100 100),Z2246,Z2246⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7003 u52 52),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R Z7024 u52 52),(R u1 Z5 1)⟩,⟨Z747,Z4107,Z747,Z747⟩,⟨(R u29 Z1474 29),(R (R Z4890 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2251,(R Z5781 u100 100),Z2251,Z2251⟩⟩,⟨⟨(R u65 Z130 65),Z3451,Z7258,(R u65 Z130 65)⟩,⟨Z1003,Z4379,Z1003,Z1003⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5063 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2382,Z6221,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z446 65),Z3620,(R (R Z7455 u52 52) u80 80),(R u65 Z446 65)⟩,⟨Z1195,(R (R (R Z4735 u8 8) u72 72) u84 84),Z1195,Z1195⟩,⟨Z1946,Z5259,Z1946,Z1946⟩,⟨(R u113 Z2553 113),Z6537,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z562,Z3873,(R Z7646 u52 52),Z562⟩,⟨Z1359,(R (R Z4808 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2156,Z5521,Z2156,Z2156⟩,⟨(R u127 (R u119 Z2822 119) 127),Z6829,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3279 64),Z7084,(R u65 Z28 65)⟩,⟨Z793,Z4155,Z793,Z793⟩,⟨(R u29 Z1501 29),Z4933,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2281,Z5978,Z2281,Z2281⟩⟩,⟨⟨Z194,Z3491,(R Z7300 u80 80),Z194⟩,⟨Z1111,Z4455,Z1111,Z1111⟩,⟨Z1737,Z5104,Z1737,Z1737⟩,⟨(R u64 Z2449 64),(R Z6306 u80 80),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z491,Z3671,Z7490,Z491⟩,⟨Z1229,(R (R Z4753 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1973,(R Z5318 u84 84),Z1973,Z1973⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6610,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z580,(R (R Z3984 u8 8) u72 72),Z7710,Z580⟩,⟨Z1391,(R (R (R Z4828 u8 8) u72 72) u100 100),Z1391,Z1391⟩,⟨Z2178,Z5582,Z2178,Z2178⟩,⟨Z2885,Z6860,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,(R Z7139 u52 52),(R u1 Z45 1)⟩,⟨Z906,(R Z4215 u100 100),Z906,Z906⟩,⟨(R u93 Z1534 93),Z4972,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),Z6058,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3534,(R Z7386 u52 52),(R Z270 u8 8)⟩,⟨Z1135,(R Z4553 u100 100),Z1135,Z1135⟩,⟨Z1789,Z5146,Z1789,Z1789⟩,⟨(R u49 Z2493 49),Z6354,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z511,Z3716,(R Z7525 u52 52),Z511⟩,⟨(R u93 Z1292 93),(R (R Z4771 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,(R Z5388 u84 84),Z2035,Z2035⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z6742 u52 52),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z611,(R (R (R Z4011 u8 8) u72 72) u100 100),Z7749,Z611⟩,⟨Z1415,(R (R Z4847 u8 8) u72 72),Z1415,Z1415⟩,⟨Z2211,Z5645,Z2211,Z2211⟩,⟨Z2979,(R Z6926 u52 52),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,(R Z7199 u80 80),(R u1 Z92 1)⟩,⟨Z960,(R Z4300 u84 84),Z960,Z960⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5007,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2334 45),Z6130,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3574,(R Z7435 u80 80),(R Z321 u8 8)⟩,⟨Z1169,(R Z4631 u103 103),Z1169,Z1169⟩,⟨(R Z1839 u52 52),(R Z5206 u84 84),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2516 113),Z6451,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z543,Z3760,Z7571,Z543⟩,⟨Z1336,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z5455,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2773,(R Z6785 u80 80),Z2773,Z2773⟩⟩,⟨⟨Z693,(R (R Z4035 u8 8) u72 72),(R Z7797 u52 52),Z693⟩,⟨(R u60 Z1432 60),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2235,(R Z5730 u103 103),Z2235,Z2235⟩,⟨(R u127 Z3042 127),Z6963,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3205 u125 125) u128 128),(R Z7053 u80 80),(R u1 Z9 1)⟩,⟨(R Z771 u80 80),(R Z4126 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2255,Z5812,Z2255,Z2255⟩⟩,⟨⟨(R Z162 u8 8),Z3456,(R Z7272 u52 52),(R Z162 u8 8)⟩,⟨(R u29 Z1044 29),Z4407,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5071,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2393 45),Z6238,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z460,Z3637,(R Z7461 u80 80),Z460⟩,⟨Z1205,(R (R Z4739 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1954,Z5266,Z1954,Z1954⟩,⟨(R u113 Z2557 113),(R Z6546 u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z566,Z3877,(R Z7673 u52 52),Z566⟩,⟨Z1368,(R (R Z4814 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2160,(R Z5534 u103 103),Z2160,Z2160⟩,⟨Z2840,Z6834,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u60 Z3283 60) 64),(R Z7101 u52 52),(R u65 Z32 65)⟩,⟨(R Z802 u8 8),Z4167,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u29 Z1506 29),(R Z4940 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2293 u100 100) u124 124),Z5994,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3498,Z7312,(R u65 Z227 65)⟩,⟨Z1118,Z4495,Z1118,Z1118⟩,⟨(R Z1760 u100 100),Z5116,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u64 Z2455 64),(R Z6311 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z498,Z3677,Z7498,Z498⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4757 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1984,(R Z5350 u84 84),Z1984,Z1984⟩,⟨(R u113 Z2617 113),(R Z6654 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z588,(R (R Z3991 u8 8) u72 72),Z7725,Z588⟩,⟨Z1396,(R (R Z4832 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2183,Z5602,Z2183,Z2183⟩,⟨(R u113 Z2921 113),(R Z6871 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3341,(R Z7158 u52 52),(R u65 Z65 65)⟩,⟨Z927,Z4227,Z927,Z927⟩,⟨(R u29 Z1554 29),Z4979,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),(R Z6078 u52 52),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z291,Z3542,(R Z7403 u80 80),Z291⟩,⟨Z1142,(R Z4567 u100 100),Z1142,Z1142⟩,⟨(R Z1815 u100 100),(R Z5152 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2498 49),Z6370,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z519,Z3722,Z7539,Z519⟩,⟨Z1309,(R (R Z4775 u8 8) u72 72),Z1309,Z1309⟩,⟨Z2044,(R Z5413 u84 84),Z2044,Z2044⟩,⟨Z2749,Z6753,Z2749,Z2749⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4015 u8 8) u72 72),(R Z7757 u52 52),(R Z616 u80 80)⟩,⟨Z1419,(R (R Z4852 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2217,(R Z5655 u103 103),Z2217,Z2217⟩,⟨Z2992,(R Z6935 u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3410,(R Z7209 u52 52),(R u1 Z102 1)⟩,⟨(R Z984 u84 84),Z4316,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1606,(R Z5016 u100 100),Z1606,Z1606⟩,⟨(R u45 Z2338 45),(R Z6146 u52 52),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z343,Z3579,(R Z7439 u80 80),Z343⟩,⟨(R Z1173 u55 55),Z4655,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u45 Z1873 45),Z5224,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2521 113),Z6466,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z547,Z3773,Z7588,Z547⟩,⟨Z1343,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z5474,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2777,Z6795,Z2777,Z2777⟩⟩,⟨⟨Z714,(R (R Z4044 u8 8) u72 72),(R Z7806 u52 52),Z714⟩,⟨Z1442,(R (R Z4872 u8 8) u72 72),Z1442,Z1442⟩,⟨Z2239,Z5739,Z2239,Z2239⟩,⟨(R Z3049 u124 124),Z6979,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3209 u125 125),(R Z7072 u80 80),(R u65 Z20 65)⟩,⟨Z778,Z4136,Z778,Z778⟩,⟨(R u93 Z1489 93),(R Z4911 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2259 60),Z5858,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R Z166 u8 8),Z3463,(R Z7281 u52 52),(R Z166 u8 8)⟩,⟨(R u93 Z1082 93),Z4427,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5080 u84 84) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6258,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z475,Z3644,(R Z7466 u80 80),Z475⟩,⟨Z1212,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1212,Z1212⟩,⟨Z1962,(R Z5286 u103 103),Z1962,Z1962⟩,⟨(R u49 Z2589 49),Z6570,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z570,(R (R Z3974 u8 8) u72 72),Z7689,Z570⟩,⟨Z1381,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1381,Z1381⟩,⟨Z2165,Z5540,Z2165,Z2165⟩,⟨(R u119 Z2869 119),(R Z6842 u52 52),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,(R Z7122 u52 52),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4182,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),Z4954,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2300 45),Z6010,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z247,Z3505,Z7355,Z247⟩,⟨Z1122,Z4520,Z1122,Z1122⟩,⟨Z1765,(R Z5128 u100 100),Z1765,Z1765⟩,⟨(R Z2482 u128 128),(R Z6322 u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z503,Z3684,(R Z7506 u52 52),Z503⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4761 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2000 u55 55),(R (R Z5363 u84 84) u100 100),(R Z2000 u55 55),(R Z2000 u55 55)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6682,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z594,(R (R Z3998 u8 8) u72 72),Z7736,Z594⟩,⟨Z1407,(R (R Z4838 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2187,(R (R Z5609 u100 100) u103 103),Z2187,Z2187⟩,⟨(R u113 Z2934 113),(R Z6895 u52 52),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3355,(R Z7173 u80 80),(R u65 Z69 65)⟩,⟨(R Z931 u84 84),Z4247,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1565 29),(R Z4992 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2324 109),(R Z6110 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3550,(R (R Z7417 u52 52) u80 80),(R Z296 u72 72)⟩,⟨Z1146,Z4599,Z1146,Z1146⟩,⟨Z1822,(R Z5168 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2508 113),Z6402,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z528,Z3735,Z7544,Z528⟩,⟨Z1322,(R (R Z4779 u8 8) u72 72),Z1322,Z1322⟩,⟨(R Z2056 u8 8),Z5432,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2758,(R Z6764 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4023 u8 8) u72 72),Z7773,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1423 60),(R (R Z4857 u8 8) u72 72),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2222,(R Z5717 u103 103),Z2222,Z2222⟩,⟨(R Z2996 u124 124),(R Z6941 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3418,Z7235,(R u65 Z116 65)⟩,⟨Z990,Z4336,Z990,Z990⟩,⟨(R u64 Z1626 64),Z5025,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 Z2358 109),Z6178,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3591,(R Z7445 u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1180,Z4687,Z1180,Z1180⟩,⟨Z1924,Z5243,Z1924,Z1924⟩,⟨(R u49 Z2529 49),Z6486,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z554,Z3830,(R Z7612 u52 52),Z554⟩,⟨Z1348,(R (R Z4800 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2136,Z5495,Z2136,Z2136⟩,⟨Z2782,Z6803,Z2782,Z2782⟩⟩,⟨⟨(R Z720 u80 80),Z4070,(R Z7820 u52 52),(R Z720 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z4878 u8 8) u72 72) u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2243,Z5748,Z2243,Z2243⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6994,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u60 Z3275 60) 64),(R (R Z7076 u52 52) u80 80),(R u65 Z24 65)⟩,⟨Z784,Z4148,Z784,Z784⟩,⟨(R u93 Z1494 93),Z4925,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2264,Z5962,Z2264,Z2264⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3471,(R Z7296 u80 80),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1101,Z4447,Z1101,Z1101⟩,⟨Z1729,Z5093,Z1729,Z1729⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6274,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z483,Z3651,(R (R Z7476 u52 52) u80 80),Z483⟩,⟨(R Z1224 u8 8),(R (R Z4747 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1968,Z5299,Z1968,Z1968⟩,⟨(R u113 Z2603 113),Z6590,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z576,(R (R Z3979 u8 8) u72 72),(R Z7699 u52 52),Z576⟩,⟨Z1385,(R (R Z4822 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2174,Z5552,Z2174,Z2174⟩,⟨(R u119 Z2876 119),Z6851,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,(R Z7131 u52 52),(R u1 Z41 1)⟩,⟨Z883,Z4194,Z883,Z883⟩,⟨(R u93 Z1530 93),Z4962,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2306 45),Z6046,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z264,Z3528,(R Z7377 u52 52),Z264⟩,⟨Z1131,Z4535,Z1131,Z1131⟩,⟨Z1782,(R Z5140 u103 103),Z1782,Z1782⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6342 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z507,Z3710,Z7517,Z507⟩,⟨(R u29 Z1261 29),(R (R Z4766 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2030,(R (R Z5375 u84 84) u100 100),Z2030,Z2030⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6716 u80 80),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z601,(R (R Z4004 u8 8) u72 72),(R Z7742 u52 52),Z601⟩,⟨Z1411,(R (R Z4842 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2198,Z5621,Z2198,Z2198⟩,⟨(R u60 Z2959 60),Z6910,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨Z88,Z3373,(R Z7192 u80 80),Z88⟩,⟨Z936,(R Z4266 u84 84),Z936,Z936⟩,⟨(R u93 Z1582 93),Z5003,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2330 45),Z6118,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3568,(R Z7427 u80 80),Z300⟩,⟨Z1151,Z4616,Z1151,Z1151⟩,⟨Z1829,(R Z5194 u84 84),Z1829,Z1829⟩,⟨(R u113 Z2512 113),Z6418,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z536,Z3741,(R Z7555 u52 52),Z536⟩,⟨Z1329,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1329,Z1329⟩,⟨(R (R Z2080 u72 72) u103 103),Z5437,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2768,(R Z6779 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4030 u8 8) u72 72),(R Z7782 u52 52),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1427,(R (R (R Z4862 u8 8) u72 72) u100 100),Z1427,Z1427⟩,⟨Z2229,Z5723,Z2229,Z2229⟩,⟨(R u60 Z3009 60),Z6951,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z7245,(R u65 Z126 65)⟩,⟨Z995,Z4356,Z995,Z995⟩,⟨(R Z1653 u80 80),Z5047,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2362 109),Z6198,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z429,Z3596,(R Z7450 u80 80),Z429⟩,⟨Z1186,Z4715,Z1186,Z1186⟩,⟨Z1937,Z5252,Z1937,Z1937⟩,⟨(R u113 Z2549 113),Z6503,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z558,Z3861,(R Z7621 u52 52),Z558⟩,⟨Z1355,(R (R Z4804 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2150,Z5512,Z2150,Z2150⟩,⟨Z2786,Z6818,Z2786,Z2786⟩⟩,⟨⟨Z729,Z4088,(R Z7835 u52 52),Z729⟩,⟨(R u29 Z1469 29),(R (R Z4884 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2247,(R Z5772 u100 100),Z2247,Z2247⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7010 u52 52),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3169 64),Z7028,(R u1 Z6 1)⟩,⟨Z748,Z4114,Z748,Z748⟩,⟨(R u29 Z1476 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2252 60),(R Z5784 u100 100),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z139,Z3452,(R Z7259 u52 52),Z139⟩,⟨Z1006,Z4388,Z1006,Z1006⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5065 u103 103),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2383 45),Z6223,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3632,(R Z7456 u80 80),(R u65 Z447 65)⟩,⟨Z1201,(R (R Z4736 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1948,(R Z5260 u103 103),Z1948,Z1948⟩,⟨(R u113 Z2554 113),Z6538,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z563,Z3874,(R Z7654 u52 52),Z563⟩,⟨Z1360,(R (R Z4809 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2157,Z5523,Z2157,Z2157⟩,⟨(R u127 (R u119 Z2828 119) 127),Z6830,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3280 64),Z7087,(R u65 Z29 65)⟩,⟨Z796,Z4156,Z796,Z796⟩,⟨(R u29 Z1502 29),Z4935,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5982,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3493,(R (R Z7301 u52 52) u80 80),(R u1 Z195 1)⟩,⟨Z1114,Z4463,Z1114,Z1114⟩,⟨Z1755,Z5106,Z1755,Z1755⟩,⟨(R u64 Z2452 64),(R Z6307 u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z492,Z3672,Z7493,Z492⟩,⟨Z1231,(R (R Z4754 u8 8) u72 72),Z1231,Z1231⟩,⟨Z1974,(R Z5325 u84 84),Z1974,Z1974⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6618,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z582,(R (R (R Z3986 u8 8) u72 72) u84 84),(R Z7712 u52 52),Z582⟩,⟨Z1392,(R (R Z4829 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2179,Z5587,Z2179,Z2179⟩,⟨(R Z2892 u128 128),(R Z6863 u52 52),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,Z7147,(R u65 Z62 65)⟩,⟨Z907,Z4219,Z907,Z907⟩,⟨(R u93 Z1535 93),Z4973,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2314 109),Z6062,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z281,Z3536,Z7390,Z281⟩,⟨Z1137,(R Z4556 u100 100),Z1137,Z1137⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5148 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2494 49),Z6358,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z512,Z3718,Z7531,Z512⟩,⟨(R u93 Z1293 93),(R (R Z4772 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2036,(R (R Z5392 u84 84) u103 103),Z2036,Z2036⟩,⟨Z2734,Z6743,Z2734,Z2734⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4012 u8 8) u72 72) u100 100),Z7751,(R Z612 u80 80)⟩,⟨Z1416,(R (R (R Z4849 u8 8) u72 72) u100 100),Z1416,Z1416⟩,⟨Z2212,Z5648,Z2212,Z2212⟩,⟨Z2989,(R Z6932 u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3384,(R Z7200 u80 80),(R u1 Z99 1)⟩,⟨Z962,(R Z4306 u84 84),Z962,Z962⟩,⟨(R u93 Z1593 93),Z5008,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2335 45),Z6131,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z322 u8 8),Z3575,(R Z7436 u80 80),(R Z322 u8 8)⟩,⟨(R Z1170 u55 55),(R Z4635 u103 103),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1840,Z5211,Z1840,Z1840⟩,⟨(R u113 Z2517 113),Z6454,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z544,Z3762,(R Z7572 u52 52),Z544⟩,⟨Z1337,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1337,Z1337⟩,⟨(R u45 Z2090 45),Z5462,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2774,(R (R Z6787 u52 52) u80 80),Z2774,Z2774⟩⟩,⟨⟨Z694,(R (R Z4036 u8 8) u72 72),Z7798,Z694⟩,⟨(R u60 Z1433 60),(R (R Z4869 u8 8) u72 72),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2236,Z5732,Z2236,Z2236⟩,⟨(R u127 Z3043 127),(R Z6965 u52 52),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3206 u125 125) u128 128),Z7055,(R u1 Z12 1)⟩,⟨(R Z772 u80 80),(R Z4128 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),Z4904,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2256 60),(R Z5824 u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R Z163 u8 8),Z3458,Z7275,(R Z163 u8 8)⟩,⟨(R u93 Z1070 93),Z4414,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5073 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),Z6242,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z466,Z3639,(R (R Z7462 u52 52) u80 80),Z466⟩,⟨Z1206,(R (R Z4740 u8 8) u72 72),Z1206,Z1206⟩,⟨Z1957,(R Z5273 u100 100),Z1957,Z1957⟩,⟨(R u113 Z2558 113),(R Z6547 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z567,Z3878,(R Z7676 u52 52),Z567⟩,⟨Z1369,(R (R Z4815 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2161,Z5535,Z2161,Z2161⟩,⟨(R u64 Z2854 64),Z6836,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3284 64),(R Z7112 u52 52),(R u65 Z34 65)⟩,⟨(R Z803 u8 8),Z4171,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u29 Z1507 29),(R Z4941 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2294 u100 100) u124 124),Z5998,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3500,Z7325,(R u65 Z232 65)⟩,⟨Z1119,Z4499,Z1119,Z1119⟩,⟨(R Z1761 u100 100),(R Z5117 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2457,(R Z6313 u80 80),Z2457,Z2457⟩⟩,⟨⟨Z499,Z3680,Z7501,Z499⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z4758 u8 8) u72 72) u100 100),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1990,(R (R Z5353 u84 84) u100 100),Z1990,Z1990⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z6662 u52 52),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z590,(R (R Z3992 u8 8) u72 72),Z7733,Z590⟩,⟨Z1402,(R (R Z4833 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2184,Z5604,Z2184,Z2184⟩,⟨(R u113 Z2927 113),(R Z6872 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,(R Z7160 u52 52),(R u65 Z66 65)⟩,⟨Z928,Z4231,Z928,Z928⟩,⟨(R u29 Z1555 29),Z4980,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z6082,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z293,Z3545,(R (R Z7405 u52 52) u80 80),Z293⟩,⟨Z1143,(R Z4583 u100 100),Z1143,Z1143⟩,⟨(R Z1817 u103 103),(R Z5155 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2505 49),(R Z6378 u52 52),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z522,Z3724,(R Z7540 u52 52),Z522⟩,⟨Z1316,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1316,Z1316⟩,⟨Z2047,Z5418,Z2047,Z2047⟩,⟨Z2750,Z6757,Z2750,Z2750⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4016 u8 8) u72 72),Z7761,(R Z617 u80 80)⟩,⟨(R u60 Z1420 60),(R (R Z4853 u8 8) u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2218,Z5658,Z2218,Z2218⟩,⟨(R Z2993 u124 124),(R Z6936 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3412,Z7212,(R u1 Z103 1)⟩,⟨(R Z985 u84 84),Z4318,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1623,(R Z5017 u100 100),Z1623,Z1623⟩,⟨(R u45 Z2339 45),Z6150,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3585,(R Z7441 u80 80),(R Z347 u72 72)⟩,⟨Z1177,Z4659,Z1177,Z1177⟩,⟨(R u45 Z1885 45),Z5233,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2522,(R Z6470 u52 52),Z2522,Z2522⟩⟩,⟨⟨Z548,Z3811,(R Z7591 u52 52),Z548⟩,⟨Z1344,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1344,Z1344⟩,⟨(R u109 Z2121 109),Z5479,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2778,Z6798,Z2778,Z2778⟩⟩,⟨⟨Z715,(R Z4058 u84 84),Z7810,Z715⟩,⟨Z1445,(R (R Z4874 u8 8) u72 72),Z1445,Z1445⟩,⟨Z2240,Z5741,Z2240,Z2240⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6986 u52 52),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u119 Z3254 119) 127),(R Z7073 u80 80),(R u65 Z21 65)⟩,⟨Z780,Z4138,Z780,Z780⟩,⟨(R u93 Z1490 93),Z4912,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2260,Z5864,Z2260,Z2260⟩⟩,⟨⟨(R Z167 u8 8),Z3464,Z7284,(R Z167 u8 8)⟩,⟨Z1091,Z4435,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5081 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2412 109),Z6262,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z478,Z3645,(R (R Z7468 u52 52) u80 80),Z478⟩,⟨Z1214,(R (R Z4744 u8 8) u72 72),Z1214,Z1214⟩,⟨Z1963,(R Z5287 u103 103),Z1963,Z1963⟩,⟨(R u49 Z2590 49),(R Z6578 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z571,(R (R Z3975 u8 8) u72 72),(R Z7691 u52 52),Z571⟩,⟨Z1382,(R (R Z4819 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2166,(R Z5544 u100 100),Z2166,Z2166⟩,⟨(R u119 Z2870 119),Z6843,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,Z7125,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4183,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z4955,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),Z6022,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z255,Z3506,Z7357,Z255⟩,⟨Z1124,(R Z4523 u103 103),Z1124,Z1124⟩,⟨Z1770,Z5131,Z1770,Z1770⟩,⟨(R Z2483 u80 80),(R (R Z6326 u52 52) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z504,Z3691,Z7509,Z504⟩,⟨Z1254,(R (R Z4762 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2001 u55 55),(R Z5369 u84 84),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6683,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z595,(R (R Z4000 u8 8) u72 72),Z7738,Z595⟩,⟨Z1408,(R (R (R Z4839 u8 8) u72 72) u100 100),Z1408,Z1408⟩,⟨Z2188,(R Z5610 u100 100),Z2188,Z2188⟩,⟨(R Z2942 u125 125),Z6901,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,Z7177,(R u65 Z70 65)⟩,⟨(R Z932 u84 84),(R Z4254 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1567 29),(R Z4994 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2326 109),(R Z6111 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3563,(R Z7421 u80 80),(R Z297 u72 72)⟩,⟨Z1147,Z4607,Z1147,Z1147⟩,⟨Z1823,(R Z5170 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2509 113),Z6406,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z531,Z3737,(R Z7546 u52 52),Z531⟩,⟨Z1323,(R (R Z4780 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2070,Z5434,Z2070,Z2070⟩,⟨Z2760,Z6768,Z2760,Z2760⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4024 u8 8) u72 72),(R Z7776 u52 52),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1424,(R (R (R Z4859 u8 8) u72 72) u100 100),Z1424,Z1424⟩,⟨Z2223,Z5718,Z2223,Z2223⟩,⟨Z2997,(R Z6943 u80 80),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3422,Z7239,(R u65 Z117 65)⟩,⟨Z991,(R Z4338 u103 103),Z991,Z991⟩,⟨Z1627,(R Z5032 u103 103),Z1627,Z1627⟩,⟨(R u109 Z2359 109),Z6186,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3593,(R Z7446 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨(R u119 Z1181 119),Z4702,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1930,Z5245,Z1930,Z1930⟩,⟨(R u49 Z2530 49),Z6494,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z555,Z3841,Z7615,Z555⟩,⟨Z1349,(R (R Z4801 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2138,Z5504,Z2138,Z2138⟩,⟨Z2783,Z6811,Z2783,Z2783⟩⟩,⟨⟨(R Z721 u80 80),Z4079,(R Z7821 u52 52),(R Z721 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z4879 u8 8) u72 72) u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2244,(R Z5754 u100 100),Z2244,Z2244⟩,⟨(R u60 Z3062 60),(R Z6995 u52 52),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u60 Z3276 60) 64),(R Z7077 u80 80),(R u65 Z25 65)⟩,⟨Z787,(R Z4150 u100 100),Z787,Z787⟩,⟨(R u93 Z1496 93),Z4926,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2269,Z5966,Z2269,Z2269⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3472,(R Z7297 u80 80),(R (R Z191 u84 84) u100 100)⟩,⟨Z1102,Z4450,Z1102,Z1102⟩,⟨Z1734,(R Z5094 u103 103),Z1734,Z1734⟩,⟨Z2435,(R Z6294 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z485,Z3652,(R (R Z7477 u52 52) u80 80),Z485⟩,⟨(R Z1225 u8 8),(R (R Z4749 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z1969,Z5308,Z1969,Z1969⟩,⟨(R u113 Z2604 113),Z6595,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z577,(R (R Z3980 u8 8) u72 72),Z7702,Z577⟩,⟨Z1388,(R (R Z4824 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2175,Z5555,Z2175,Z2175⟩,⟨Z2878,Z6853,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,Z7132,(R u1 Z42 1)⟩,⟨Z894,Z4196,Z894,Z894⟩,⟨(R u93 Z1531 93),Z4966,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2307 45),Z6050,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z267,Z3530,Z7380,Z267⟩,⟨Z1132,Z4539,Z1132,Z1132⟩,⟨Z1783,Z5141,Z1783,Z1783⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6343 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z508,Z3712,Z7519,Z508⟩,⟨(R u93 Z1281 93),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2031,(R (R Z5376 u84 84) u100 100),Z2031,Z2031⟩,⟨(R u113 Z2713 113),(R Z6725 u52 52),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z605,(R (R Z4006 u8 8) u72 72),Z7743,Z605⟩,⟨Z1412,(R (R Z4843 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2199,(R Z5628 u103 103),Z2199,Z2199⟩,⟨(R u60 Z2962 60),(R Z6911 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R Z7195 u80 80),(R u1 Z89 1)⟩,⟨Z941,(R Z4286 u84 84),Z941,Z941⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5004 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2331 45),Z6119,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z315,Z3569,(R (R Z7428 u52 52) u80 80),Z315⟩,⟨Z1154,(R Z4623 u103 103),Z1154,Z1154⟩,⟨Z1831,(R Z5196 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2513 113),(R Z6426 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z537,Z3756,Z7559,Z537⟩,⟨Z1330,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1330,Z1330⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5439,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2769,(R Z6782 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z671,(R (R Z4031 u8 8) u72 72),(R Z7784 u52 52),Z671⟩,⟨(R u60 Z1428 60),(R (R (R Z4863 u8 8) u72 72) u100 100),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2230,(R Z5725 u103 103),Z2230,Z2230⟩,⟨(R u127 Z3037 127),(R Z6953 u52 52),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,Z7248,(R u65 Z127 65)⟩,⟨Z997,Z4362,Z997,Z997⟩,⟨(R Z1654 u128 128),Z5052,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2363 109),Z6202,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,(R Z7451 u80 80),(R u65 Z434 65)⟩,⟨(R u119 Z1187 119),Z4716,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1940,Z5254,Z1940,Z1940⟩,⟨(R u113 Z2550 113),(R Z6510 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z559,Z3864,Z7625,Z559⟩,⟨Z1356,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1356,Z1356⟩,⟨Z2151,(R Z5513 u103 103),Z2151,Z2151⟩,⟨(R u127 (R u119 Z2815 119) 127),Z6822,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨Z741,(R Z4091 u103 103),(R Z7840 u52 52),Z741⟩,⟨(R u29 Z1470 29),(R (R Z4885 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2248 60),(R Z5775 u100 100),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 (R Z3076 u52 52) 60),Z7011,(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34640 ok34640)
