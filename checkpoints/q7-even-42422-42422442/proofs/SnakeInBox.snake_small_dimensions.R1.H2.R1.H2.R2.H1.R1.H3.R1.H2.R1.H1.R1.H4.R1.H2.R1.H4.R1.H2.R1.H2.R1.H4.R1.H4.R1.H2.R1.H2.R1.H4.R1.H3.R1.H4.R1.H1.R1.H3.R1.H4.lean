import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s35564 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1024065) (lf 7674638242969750470664) (lf 90119)) (node (lf 1368103) (lf 783720904101576748) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 7896026204447548293148) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 9298167931624653324364) (lf 1663131) (lf 1663131))) (node (node (lf 598025) (lf 3408175) (lf 8707800028486463782924) (lf 598025)) (node (lf 130304007577765) (lf 954868679756505152) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670170696942895236) (lf 9298023791147809767454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 747682759824424974) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175837705) (lf 3539291) (lf 7674593214670058078230) (lf 26939175837705)) (node (lf 12886352044) (lf 1144052852273938499) (lf 12886352044) (lf 12886352044)) (node (lf 130305886871749) (lf 7527082325669036064814) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 1130512369261789222) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 153935386165256) (lf 123156241842192) (lf 7231952430489609371686) (lf 153935386165256)) (node (lf 135802102669479) (lf 954868679756480528) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879316) (lf 9371954894725486215220) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826975260759) (lf 1130533262801600592) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1335443) (lf 3178765) (lf 8707745983091911983112) (lf 1335443)) (node (lf 3288653833) (lf 810743601377476654) (lf 3288653833) (lf 3288653833)) (node (lf 4362592311) (lf 9371846795140289593372) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1130481580922486792) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957888523) (lf 3359035) (lf 6789149494732342476814) (lf 24740957888523)) (node (lf 25841409253391) (lf 963880277192015939) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453641) (lf 9298122870339612098590) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 747682760227078164) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161436819) (lf 3195253) (lf 8560172038198548529174) (lf 14161436819)) (node (lf 31339638464533) (lf 783713199668314128) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027415751) (lf 9298059828740921819182) (lf 14027415751) (lf 14027415751)) (node (lf 1144045712696983726) (lf 1130511270421233712) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537312397) (lf 810737553593761820) (lf 7305793455477668479024) (lf 10537312397)) (node (lf 3825655861) (lf 963886874261880848) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248672326) (lf 9298077847537477845046) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577650871) (lf 6124949611188743929864) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 9076861008551869251592) (lf 13221601413)) (node (lf 10920940896786848202760) (lf 864790095440904244) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 17114325175) (lf 6641602572536254922782) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 1130512367248523272) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093893) (lf 3293509) (lf 6789149498030877360148) (lf 112710479093893)) (node (lf 131403384971407) (lf 1135019269370642508) (lf 131403384971407) (lf 131403384971407)) (node (lf 13490512009) (lf 7379517379178834346028) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 792718756635082774) (lf 16577847527) (lf 16577847527))) (node (node (lf 954848892909928580) (lf 3539325) (lf 6789194542823244169252) (lf 954848892909928580)) (node (lf 103916265447589) (lf 954857684640038928) (lf 103916265447589) (lf 103916265447589)) (node (lf 1071978771065127054) (lf 9372080992216517935150) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7315529777) (lf 936849887965347896) (lf 7315529777) (lf 7315529777))) (node (node (lf 8191210140077751713934) (lf 1134996726765027356) (lf 8707908139066776682552) (lf 8191210140077751713934)) (node (lf 499755) (lf 7895918118056491204636) (lf 499755) (lf 499755)) (node (lf 15101255893) (lf 7822338327135587500096) (lf 15101255893) (lf 15101255893)) (node (lf 135256306679992) (lf 6789068426640514777096) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 7674584201973245181964) (lf 10134560903)) (node (lf 26941055082509) (lf 918834390481076278) (lf 26941055082509) (lf 26941055082509)) (node (lf 1614019) (lf 8264952079822667284510) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 738675560435449868) (lf 942183) (lf 942183))) (node (node (lf 9961448981879765196810) (lf 3244369) (lf 9076680871163843870740) (lf 9961448981879765196810)) (node (lf 3288719377) (lf 1008923977362178134) (lf 3288719377) (lf 3288719377)) (node (lf 15772262603) (lf 7896125292435443646508) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 882795697320525860) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488007) (lf 98966985670672) (lf 8781541981979301953572) (lf 100615985488007)) (node (lf 65424767508519) (lf 918833285130780688) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 8265042163909842763828) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936101522781798484) (lf 1130531062973005892) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1368227) (lf 864777994370547742) (lf 8781587036667273412678) (lf 1368227)) (node (lf 1564827) (lf 7379481341585722294300) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 9298077857433082495048) (lf 1007711) (lf 1007711)) (node (lf 9335178535360133824700) (lf 9076473698983914684424) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 9076590792574226530312) (lf 1106053)) (node (lf 100617059360903) (lf 864785697394393132) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559221) (lf 7379562406379015110684) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 9371909876321398472788) (lf 6510321741) (lf 6510321741))) (node (node (lf 109960357789828) (lf 3375413) (lf 6789068429939049660430) (lf 109960357789828)) (node (lf 130303739076749) (lf 1008911876090257472) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 7896107270340352737310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 1130512367651176462) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035244958226898321416) (lf 3440993) (lf 7231916392896497319958) (lf 10035244958226898321416)) (node (lf 12282405043) (lf 783712100156669968) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 9371756733043346669614) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 1130531060959739942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 253979) (lf 138546787147792) (lf 8781478932684030279718) (lf 253979)) (node (lf 135801968418967) (lf 1144019866924613648) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 7822284278442500816950) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386390070) (lf 1062977065811017832) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 872488965) (lf 3211535) (lf 8560181037701221892104) (lf 872488965)) (node (lf 7046750217) (lf 864786790463569966) (lf 7046750217) (lf 7046750217)) (node (lf 4228309039) (lf 9298077833243826683932) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1130485978969063432) (lf 16980353229) (lf 16980353229))) (node (node (lf 24740957921293) (lf 3506491) (lf 8560081961807954444302) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 1144024269602144328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259970569) (lf 9372080983420424912926) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 882790749048438804) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004465171) (lf 3342709) (lf 8560226081394077073430) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 900806791724777488) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040845521) (lf 8265060175009817395246) (lf 16040845521) (lf 16040845521)) (node (lf 7449976881) (lf 1130517867491098672) (lf 7449976881) (lf 7449976881))) (node (node (lf 14832345229) (lf 878301993364799516) (lf 8560181059691454447664) (lf 14832345229)) (node (lf 466999) (lf 1008923970718318608) (lf 466999) (lf 466999)) (node (lf 12618104422856248573974) (lf 8265105215404137693238) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310192311) (lf 8559919828922833928200) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 6051198665889813790732) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 954862087988478004) (lf 7181033515) (lf 7181033515)) (node (lf 1581121) (lf 7895981169550786134046) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 1130531058946473992) (lf 2089183) (lf 2089183))) (node (node (lf 918820095354028164) (lf 3260743) (lf 7674638249566820237332) (lf 918820095354028164)) (node (lf 8781505959783715651726) (lf 963886879429279828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455598217) (lf 9297978762848117375020) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 936833944711200790) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087519248516) (lf 3441023) (lf 8560081973902582349860) (lf 954862087519248516)) (node (lf 134702591025301) (lf 1144008871808172048) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535388905489) (lf 9297978767246163886132) (lf 44535388905489) (lf 44535388905489)) (node (lf 663601) (lf 1062950677531951160) (lf 663601) (lf 663601))) (node (node (lf 15101075613) (lf 1144000075715338268) (lf 8707755023276515573828) (lf 15101075613)) (node (lf 516123) (lf 6420241642551826022428) (lf 516123) (lf 516123)) (node (lf 1843415) (lf 9371864829330008408128) (lf 1843415) (lf 1843415)) (node (lf 2089211) (lf 8559955857719852957704) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 6494001588452941152268) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 954863182198366262) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1613893) (lf 7379517371482252951582) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1130500272888872972) (lf 1990885) (lf 1990885))) (node (node (lf 11745222795) (lf 3473749) (lf 9002947938064399990804) (lf 11745222795)) (node (lf 35737416605713) (lf 1144031964036055126) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679437) (lf 7896161321232462676012) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1044925283906158628) (lf 1941613) (lf 1941613))) (node (node (lf 819742003734659206) (lf 107214597963792) (lf 9002947946860493013028) (lf 819742003734659206)) (node (lf 65424633159703) (lf 1135006070465789968) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718232147) (lf 7896125296833490157620) (lf 7718232147) (lf 7718232147)) (node (lf 16443662517) (lf 1098986071620747332) (lf 16443662517) (lf 16443662517))) (node (node (lf 3557138469) (lf 954852741804097566) (lf 9076843028238220197958) (lf 3557138469)) (node (lf 2056371) (lf 9371729701549977747484) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 9298122893429356281928) (lf 1810643) (lf 1810643)) (node (lf 1148555360443678942) (lf 7674584199774221926408) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 8560117987306438590472) (lf 1597573)) (node (lf 1035923583015338118) (lf 918841537910636588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12685058221) (lf 8265006121918684200988) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 9298167937122211463254) (lf 8389369941) (lf 8389369941))) (node (node (lf 9597722763) (lf 3506485) (lf 6789077437138304417806) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 1135014321366990912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15503909063) (lf 7896125284738862252062) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 1130531059349127182) (lf 15906709733) (lf 15906709733))) (node (node (lf 1204243) (lf 3162467) (lf 9076590800270807924758) (lf 1204243)) (node (lf 16308953267) (lf 900805692213133328) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 9297978763947629002798) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 1130534359494672422) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269907) (lf 139651063988240) (lf 9076861025044543668262) (lf 1269907)) (node (lf 7010591510958326464662) (lf 1008916274136809488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443416773) (lf 7527172402059630149686) (lf 16443416773) (lf 16443416773)) (node (lf 17114783987) (lf 1130537662458789992) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 8560226073697495678984) (lf 4630683653)) (node (lf 3825508361) (lf 963865983540813870) (lf 3825508361) (lf 3825508361)) (node (lf 8523341871) (lf 9298113862040845713436) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 1130494775062216712) (lf 6510338135) (lf 6510338135))) (node (node (lf 80999653353768227677749252) (lf 3440961) (lf 8707538824106122330132) (lf 80999653353768227677749252)) (node (lf 97318524510375) (lf 954875284275494988) (lf 97318524510375) (lf 97318524510375)) (node (lf 12101532530700077006856) (lf 8264925065921484406828) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449927751) (lf 1130517865612050452) (lf 7449927751) (lf 7449927751))) (node (node (lf 5704687637) (lf 3277175) (lf 9076843001849941131286) (lf 5704687637)) (node (lf 93091568025196665124454420) (lf 1008893184392282128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16040681615) (lf 8265096203806836424750) (lf 16040681615) (lf 16040681615)) (node (lf 909393) (lf 1130533260654116912) (lf 909393) (lf 909393))) (node (node (lf 10551960965571011592206) (lf 918820090991370268) (lf 7305793459875714990136) (lf 10551960965571011592206)) (node (lf 532537) (lf 1144037459110920208) (lf 532537) (lf 532537)) (node (lf 14430134423) (lf 9371954895824997842998) (lf 14430134423) (lf 14430134423)) (node (lf 16577896633) (lf 6789041405042750504968) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 8559955859918876213260) (lf 2617319431)) (node (lf 15772000427) (lf 1135006073083625524) (lf 15772000427) (lf 15772000427)) (node (lf 12953559225) (lf 7822203200455068467230) (lf 12953559225) (lf 12953559225)) (node (lf 6510321745) (lf 1130534357481406472) (lf 6510321745) (lf 6510321745))) (node (node (lf 918828892453707908) (lf 3424585) (lf 7674674278363839266836) (lf 918828892453707908)) (node (lf 35737416622125) (lf 1008922877850550356) (lf 35737416622125) (lf 35737416622125)) (node (lf 15638077641) (lf 8265006130714777223212) (lf 15638077641) (lf 15638077641)) (node (lf 860233) (lf 1107970730551590934) (lf 860233) (lf 860233))) (node (node (lf 3691241495) (lf 85766403489808) (lf 7674674287159932289060) (lf 3691241495)) (node (lf 9002857885867424759972) (lf 918829986595848208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 7822284277342989189172) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 1130537659237564472) (lf 16443662547) (lf 16443662547))) (node (node (lf 123158188507292) (lf 783713201077731358) (lf 8707800059272789360708) (lf 123158188507292)) (node (lf 94905178124558540946620442) (lf 7379472334386467536924) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843401) (lf 9371900858127027437632) (lf 1843401) (lf 1843401)) (node (lf 8389566573) (lf 6124994647185017716744) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 7674638245168773726220) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 1008906383028650038) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 97926681115941660810297348) (lf 8264961087021922041886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 936833944040112140) (lf 1990887) (lf 1990887))) (node (node (lf 11745353871) (lf 3408215) (lf 6493992586751244533782) (lf 11745353871)) (node (lf 401425) (lf 1135030262339436640) (lf 401425) (lf 401425)) (node (lf 59928820162573) (lf 9298122878036193493036) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 792724797103849499) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851398) (lf 109964249595920) (lf 9003056033251550101540) (lf 963870386419851398)) (node (lf 93696104703966975552176150) (lf 918834384642424848) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309215443) (lf 7896161325630509187124) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 1062958374113345606) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229502117) (lf 1008893184392585246) (lf 9076843033735778336848) (lf 125906229502117)) (node (lf 9224227824150015983770) (lf 7896017197248293535772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 9372081006510169096264) (lf 1827027) (lf 1827027)) (node (lf 9408965512754617893054) (lf 6789149491433807593480) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 9076626821371245559816) (lf 1597575)) (node (lf 3825524773) (lf 1008913530458210348) (lf 3825524773) (lf 3825524773)) (node (lf 16980091053) (lf 7822320292945868685340) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 85221278965768) (lf 8389369885) (lf 8389369885))) (node (node (lf 1155085) (lf 3424567) (lf 7674584203072756809742) (lf 1155085)) (node (lf 1433647) (lf 918844280247222307) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 8265096195010743402526) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1098963530759962638) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 3285391) (lf 8560117995003019984918) (lf 12013707411)) (node (lf 31339638579237) (lf 1008892084880637968) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707800064226900869260) (lf 9298023799943902789678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 828759098861748272) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164980977407000588) (lf 774704902311346204) (lf 8707691961886615994416) (lf 10478164980977407000588)) (node (lf 9076653869361651826838) (lf 963882476215304208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 9298059833138968330294) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783959) (lf 1108015261108060268) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11074084997) (lf 3391763) (lf 9076734907762302648328) (lf 11074084997)) (node (lf 7046897713) (lf 1135002774548742190) (lf 7046897713) (lf 7046897713)) (node (lf 12953575583) (lf 9371909845535072895004) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 1130504670667014152) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049483) (lf 3178821) (lf 7674584206371291693076) (lf 95118293049483)) (node (lf 97318524477583) (lf 1008918473160097859) (lf 97318524477583) (lf 97318524477583)) (node (lf 110514274869385) (lf 7822230229749414133804) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1098963531162615828) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283283) (lf 3219847) (lf 7305658340891777351716) (lf 117110136283283)) (node (lf 134702591025331) (lf 819749693805658128) (lf 134702591025331) (lf 134702591025331)) (node (lf 1071978771065159878) (lf 9298122879135705120814) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315726417) (lf 1107982275759226928) (lf 7315726417) (lf 7315726417))) (node (node (lf 12819095703) (lf 954870333855924252) (lf 9076680890955053170744) (lf 12819095703)) (node (lf 12953526453) (lf 6715326497336932417564) (lf 12953526453) (lf 12953526453)) (node (lf 14430036119) (lf 7896107289032050409536) (lf 14430036119) (lf 14430036119)) (node (lf 2007273) (lf 5534689829625983565832) (lf 2007273) (lf 2007273)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 6125057699778824273932) (lf 4764852231)) (node (lf 1417261) (lf 1144021519816441908) (lf 1417261) (lf 1417261)) (node (lf 565315) (lf 7084360459103108497438) (lf 565315) (lf 565315)) (node (lf 1843409) (lf 1130538755527983112) (lf 1843409) (lf 1843409))) (node (node (lf 25840603766799) (lf 3391821) (lf 7305793440084505690132) (lf 25840603766799)) (node (lf 3288719377) (lf 1144030864524427348) (lf 3288719377) (lf 3288719377)) (node (lf 8560226109437932765320) (lf 7896107278036934131756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 792723704772952100) (lf 7449976939) (lf 7449976939))) (node (node (lf 84023517546408279781031942) (lf 94568939094032) (lf 7674728330355460833316) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 1144009971319816208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396644407632368042000) (lf 9371810779537410097204) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16309182643) (lf 1130512371275055172) (lf 16309182643) (lf 16309182643))) (node (node (lf 319523) (lf 819744752982736926) (lf 8707908145663846449220) (lf 319523)) (node (lf 1548443) (lf 8264916049926136627228) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 9298167925027583557696) (lf 761931) (lf 761931)) (node (lf 1139548161054703836) (lf 7305586267904576503816) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 73733) (lf 3440941) (lf 7231952416195958210572) (lf 73733)) (node (lf 130304007577771) (lf 1135014320695902262) (lf 130304007577771) (lf 130304007577771)) (node (lf 117111747289221) (lf 7527136360068471586846) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 1062934733606715404) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898509) (lf 3539287) (lf 9076536757075279380502) (lf 44531361898509)) (node (lf 105564995961004) (lf 1144037461594194016) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827885064449117683724) (lf 9372080991117006307372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590605) (lf 828753601303609382) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825377289) (lf 116553870237712) (lf 7674638259462424887334) (lf 3825377289)) (node (lf 101717107957911) (lf 1135007169977434128) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 8265105214304626065460) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 1130538759688732742) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1026919682631049378) (lf 1135014319085289502) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362575901) (lf 7084369465202851627036) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 9371900864724097204300) (lf 1728715) (lf 1728715)) (node (lf 1040481) (lf 8707610875103090622472) (lf 1040481) (lf 1040481)))))) (node (node (node (node (node (lf 155659) (lf 8389402689) (lf 8560081958509419560968) (lf 155659)) (node (lf 3691372583) (lf 878297596391964716) (lf 3691372583) (lf 3691372583)) (node (lf 4094009373) (lf 8264961085922410414108) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 9371954907919625748556) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9195012228) (lf 3440943) (lf 8707908114877520871436) (lf 9195012228)) (node (lf 103915728511117) (lf 963875884313002048) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412670172895966150788) (lf 9371810767442782191646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 792718756098211854) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361882121) (lf 3318163) (lf 8560036930209727168534) (lf 44531361882121)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 7896017207143898185774) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 936839992360697894) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 153935386148872) (lf 123151745310736) (lf 7674674288259443916838) (lf 153935386148872)) (node (lf 135802102669463) (lf 963875879145439248) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916741) (lf 9372080995515052818484) (lf 14295916741) (lf 14295916741)) (node (lf 69826975162455) (lf 1130534362313244752) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1597587) (lf 3195149) (lf 9002893888271801679880) (lf 1597587)) (node (lf 7046832167) (lf 819750800632234030) (lf 7046832167) (lf 7046832167)) (node (lf 4362592303) (lf 7822338307344378200092) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 698139315229851656) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932939) (lf 3391803) (lf 8560036925811680657422) (lf 42333143932939)) (node (lf 61026049810447) (lf 1135017065582231619) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259986953) (lf 9371909846634584522782) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 792718756500865044) (lf 15369543845) (lf 15369543845))) (node (node (lf 7748434236364146507923) (lf 3228021) (lf 8707745990788493377558) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 810734797835190288) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966988999) (lf 9371846805035894243374) (lf 14966988999) (lf 14966988999)) (node (lf 7449976937) (lf 891809493645049904) (lf 7449976937) (lf 7449976937))) (node (node (lf 12684861589) (lf 810733699330375708) (lf 7674728336952530599984) (lf 12684861589)) (node (lf 3825655861) (lf 1008922871206674448) (lf 3825655861) (lf 3825655861)) (node (lf 12617996332616565440534) (lf 9371864823832450269238) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310421719) (lf 6493884492663606050824) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074183301) (lf 3473689) (lf 6493893502061884063756) (lf 11074183301)) (node (lf 10920940896786848186376) (lf 900818892459933748) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 12819226783) (lf 7379472335485979164702) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 936833943771676680) (lf 1827031) (lf 1827031))) (node (node (lf 112711552835717) (lf 3162439) (lf 7674593213570546450452) (lf 112711552835717)) (node (lf 131403384938639) (lf 1144026466477916236) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 7527091331768779194412) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 828747553654112278) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087519248530) (lf 3359103) (lf 7231916400593078714404) (lf 954862087519248530)) (node (lf 103916265447573) (lf 963864884028997648) (lf 103916265447573) (lf 103916265447573)) (node (lf 1071978770662473870) (lf 7084369478396991160372) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 860241) (lf 1130517868027969592) (lf 860241) (lf 860241))) (node (node (lf 12953313437) (lf 1134992876326379548) (lf 9076861034940148318264) (lf 12953313437)) (node (lf 1007677) (lf 8264852999531353325596) (lf 1007677) (lf 1007677)) (node (lf 14430150857) (lf 7896125303430559924288) (lf 14430150857) (lf 14430150857)) (node (lf 1024123) (lf 7231790284410349322248) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 8560027917512914272268) (lf 11208302727)) (node (lf 59926672416805) (lf 918834384642531382) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630403) (lf 9297969747952281223198) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 747682759690207244) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961448981879765196806) (lf 3375445) (lf 7674737328758622568468) (lf 9961448981879765196806)) (node (lf 4362477613) (lf 1135024764781297750) (lf 4362477613) (lf 4362477613)) (node (lf 13758980235) (lf 8265060173910305767468) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 891802896575283236) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532423) (lf 98960543219728) (lf 8560226089090658467876) (lf 118208171532423)) (node (lf 65424767508503) (lf 954862082686615568) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 9298059832039456702516) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 1062957274601717828) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1400995) (lf 900806791725080606) (lf 9002947965552190685254) (lf 1400995)) (node (lf 2056383) (lf 7895990175650529263644) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 9371864833728054919240) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 6125057697579801018376) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 7231952413996934955016) (lf 1138821)) (node (lf 127005875364007) (lf 864785690951942188) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559213) (lf 7527136358968959959068) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 9298167936022699835476) (lf 8389402717) (lf 8389402717))) (node (node (lf 13422895238) (lf 3391797) (lf 6051207674188580175886) (lf 13422895238)) (node (lf 130304812884109) (lf 1008913531800387648) (lf 130304812884109) (lf 130304812884109)) (node (lf 12027736550504384708614) (lf 9298059819944828796958) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693605) (lf 936833944174329870) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605750796) (lf 3473761) (lf 7674638250666331865110) (lf 10035389090457605750796)) (node (lf 12148170899) (lf 810733698323546128) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301325) (lf 7379517380278345973806) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413527748780) (lf 1062940781927301158) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 221203) (lf 138551552344080) (lf 9002839861568947552294) (lf 221203)) (node (lf 105015642742935) (lf 918844280247222288) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804037) (lf 7896071254737473241142) (lf 14832804037) (lf 14832804037)) (node (lf 13798732086116386258998) (lf 1130533264412213352) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 8707754990291166740488) (lf 1409392645)) (node (lf 3825606693) (lf 900815587818102830) (lf 3825606693) (lf 3825606693)) (node (lf 4228309023) (lf 9371864809538799108124) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 738675560167014408) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143965709) (lf 3350935) (lf 9076861011850404134926) (lf 42333143965709)) (node (lf 91277957880799342247591950) (lf 954875276826345507) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874249) (lf 7084333445201925619756) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 891797948303196180) (lf 7047274567) (lf 7047274567))) (node (node (lf 1946329093) (lf 3162487) (lf 8707800033984021921814) (lf 1946329093)) (node (lf 93091568025198314593337380) (lf 918821190502694928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040730767) (lf 9298077843139431333934) (lf 16040730767) (lf 16040730767)) (node (lf 909417) (lf 1044931880975925296) (lf 909417) (lf 909417))) (node (node (lf 8117414155484147122316) (lf 864780749122306076) (lf 8560226095687728234544) (lf 8117414155484147122316)) (node (lf 4362543157) (lf 1135024762163740688) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 9298122883533751631926) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372058511608756486326) (lf 8707493781512778776584) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1105927) (lf 3440925) (lf 6493920523659648335884) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 963869282075697204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11806208975238779568176) (lf 8264916051025648255006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826975) (lf 1062934733338279944) (lf 1826975) (lf 1826975))) (node (node (lf 918828891447050372) (lf 3293511) (lf 8560081965106489327636) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 963886874261880899) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638012101) (lf 7379562415175108132908) (lf 15638012101) (lf 15638012101)) (node (lf 15503777959) (lf 1130517865746268182) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 3506559) (lf 8707655926492527198244) (lf 1237015)) (node (lf 103915996881045) (lf 810743593928343568) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 9371765743541136310324) (lf 6510223437) (lf 6510223437)) (node (lf 13577299093589848621104) (lf 1130533261190987832) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 12886196380) (lf 1144021518205829148) (lf 9002902928456405270596) (lf 12886196380)) (node (lf 1007679) (lf 6641602571436743295004) (lf 1007679) (lf 1007679)) (node (lf 1761481) (lf 7896161332227578953792) (lf 1761481) (lf 1761481)) (node (lf 2056435) (lf 8707529810309797806088) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355835527) (lf 3375401) (lf 6789149493632830849036) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 954870335600754742) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 46734412161093) (lf 7527091324072197799966) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 828747552983023628) (lf 1876163) (lf 1876163))) (node (node (lf 96217938911367) (lf 3490133) (lf 8707908119275567382548) (lf 96217938911367)) (node (lf 4362477613) (lf 1144031961552699459) (lf 4362477613) (lf 4362477613)) (node (lf 42336231399437) (lf 8265096202707324796972) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 1062939682415673380) (lf 8389501005) (lf 8389501005))) (node (node (lf 963857191810515078) (lf 105564055535632) (lf 9076734923155465437220) (lf 963857191810515078)) (node (lf 93694038668630720082395158) (lf 1144013269854748688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430150867) (lf 8265060178308352278580) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576181) (lf 1130517868967493702) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6778429477) (lf 954849988058832926) (lf 9076861042636729712710) (lf 6778429477)) (node (lf 1400987) (lf 7084360458003596869660) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 9371909869724328706120) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678910) (lf 8560027915313891016712) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 8707691939896383438856) (lf 1138823)) (node (lf 1035927981061849222) (lf 954857689941966892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12685058205) (lf 9298023790048298139676) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 9371954913417183887446) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3522869) (lf 8707538820807587446798) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 1144019869408149568) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430036103) (lf 9298077834343338311710) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 1062934733740933134) (lf 16443580645) (lf 16443580645))) (node (node (lf 1543675923) (lf 3195235) (lf 7231952421693516349462) (lf 1543675923)) (node (lf 16308920467) (lf 918820090991050768) (lf 16308920467) (lf 16308920467)) (node (lf 130305886822541) (lf 7379562416274619760686) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 1098969578946330662) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269899) (lf 734173611149213724) (lf 7231952435987167510576) (lf 1269899)) (node (lf 9076653869361651925158) (lf 1135017065582231568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295802005) (lf 7822320307239519846454) (lf 14295802005) (lf 14295802005)) (node (lf 16577880279) (lf 1130538761970434152) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630814725) (lf 3457297) (lf 8707800026287440527368) (lf 4630814725)) (node (lf 7046897701) (lf 963877534318641198) (lf 7046897701) (lf 7046897701)) (node (lf 8523341855) (lf 9371900838335818137628) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 792718755695558664) (lf 8523620447) (lf 8523620447))) (node (node (lf 81000833945388945089052676) (lf 3473729) (lf 6493992585651732906004) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 963882476215304227) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455614661) (lf 9371729710346070769708) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 1044920335634071572) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465157) (lf 3309943) (lf 9076861016248450646038) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 1134993975837704208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14966907023) (lf 9298113871936450363438) (lf 14966907023) (lf 14966907023)) (node (lf 909361) (lf 1071953478740197424) (lf 909361) (lf 909361))) (node (node (lf 10551960982613777399830) (lf 918841536836894748) (lf 7674728341350577111096) (lf 10551960982613777399830)) (node (lf 106115288719541) (lf 1144052852273938448) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038151) (lf 9372080996614564446262) (lf 14967038151) (lf 14967038151)) (node (lf 2023657) (lf 7674485120582419595272) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 6493929530858903093260) (lf 4764803079)) (node (lf 11745452171) (lf 1135014320561684532) (lf 11745452171) (lf 11745452171)) (node (lf 12953559217) (lf 7895990176750040891422) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457348688) (lf 1098963530357309448) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1171471) (lf 3457353) (lf 8560117993903508357140) (lf 1171471)) (node (lf 26941189365777) (lf 1135023665269669972) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027399305) (lf 9371810775139363586092) (lf 14027399305) (lf 14027399305)) (node (lf 15638257865) (lf 747687708499165220) (lf 15638257865) (lf 15638257865))) (node (node (lf 5838725143) (lf 107212852920336) (lf 8560118002699601379364) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 963865983540641808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 7896071253637961613364) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 1107986673805738040) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033958558) (lf 878297595452440606) (lf 8781587035567761784900) (lf 15033958558)) (node (lf 1564861) (lf 7527046286976412385308) (lf 1564861) (lf 1564861)) (node (lf 123159665344712) (lf 8265105220901695832128) (lf 123159665344712) (lf 123159665344712)) (node (lf 114852565098911132447113276) (lf 6493929528659879837704) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 8560081960708442816524) (lf 7305658333200028598407)) (node (lf 90673421238059478307602444) (lf 1008913531129298998) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926681115943859833552900) (lf 9297978755151535980574) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1130517865075179532) (lf 1892547) (lf 1892547))) (node (node (lf 783713206178758790) (lf 3424599) (lf 6789140491931134230550) (lf 783713206178758790)) (node (lf 4362477585) (lf 1135030259721961539) (lf 4362477585) (lf 4362477585)) (node (lf 59928551661581) (lf 9371909854331165917228) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 792724804284579878) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1543675913) (lf 112155286855696) (lf 9076861023945032040484) (lf 1543675913)) (node (lf 93696104730989123407757334) (lf 954863182198259728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 8265096207105371308084) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 1130533262130511942) (lf 16443547829) (lf 16443547829))) (node (node (lf 125905692565637) (lf 1008913529518686238) (lf 9076861048134287851600) (lf 125905692565637)) (node (lf 1548349) (lf 8264952078723155656732) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 7896161338824648720460) (lf 1827019) (lf 1827019)) (node (lf 1040509) (lf 7231871349203642138632) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 7305793433487435923464) (lf 1204363)) (node (lf 2617548809) (lf 1135001675037114412) (lf 2617548809) (lf 2617548809)) (node (lf 16980091037) (lf 7896107269240841109532) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 698134917183275016) (lf 15101305045) (lf 15101305045))) (node (node (lf 15944059559947) (lf 3473719) (lf 8560027918612425900046) (lf 15944059559947)) (node (lf 26941189316623) (lf 918844286085726280) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 9298113863140357341214) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 698140415546802196) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 3457393) (lf 8707691947592964833302) (lf 14161191059)) (node (lf 31339638579221) (lf 1134992876326060048) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898132620) (lf 7527172397661583638574) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452463) (lf 828759096714264624) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478164998020038606868) (lf 878296495806578716) (lf 8781478938181588418608) (lf 10478164998020038606868)) (node (lf 9076653868811560468630) (lf 1008918473160097808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 9371846809433940754486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 1130538762238869612) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221568645) (lf 3277079) (lf 8707908112678497615880) (lf 13221568645)) (node (lf 7046832137) (lf 1135002771931029550) (lf 7046832137) (lf 7046832137)) (node (lf 17114341567) (lf 9298167905236374257692) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 882790748243132424) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093899) (lf 3195205) (lf 8560027921910960783380) (lf 112710479093899)) (node (lf 131403519221927) (lf 1008918479804039244) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399367) (lf 8264952087519248678956) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 1130537656821645332) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 3391869) (lf 7674593222366639472676) (lf 99516339626117)) (node (lf 99517816152213) (lf 864785690750451728) (lf 99517816152213) (lf 99517816152213)) (node (lf 999913480043151502) (lf 9371909855430677545006) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315726385) (lf 1130538758212337712) (lf 7315726385) (lf 7315726385))) (node (node (lf 14966579351) (lf 963856087936163868) (lf 7674737348549831868472) (lf 14966579351)) (node (lf 105565532897460) (lf 7084261378811794538524) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577650839) (lf 8265042170506912530496) (lf 16577650839) (lf 16577650839)) (node (lf 16443580601) (lf 6051198663690790535176) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764917767) (lf 3490079) (lf 6493992581253686394892) (lf 4764917767)) (node (lf 26941055131685) (lf 864791194952532022) (lf 26941055131685) (lf 26941055131685)) (node (lf 581699) (lf 7379508364282998194206) (lf 581699) (lf 581699)) (node (lf 843877) (lf 698136016963354636) (lf 843877) (lf 843877))) (node (node (lf 25840603750411) (lf 3440973) (lf 7674728321559367811092) (lf 25840603750411)) (node (lf 401455) (lf 1144030862041055299) (lf 401455) (lf 401455)) (node (lf 1663051) (lf 9298059827641410191404) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1130500274499485732) (lf 7315742795) (lf 7315742795))) (node (node (lf 100615985488019) (lf 107213926793232) (lf 8560172045895129923620) (lf 100615985488019)) (node (lf 1499191) (lf 819754091852234768) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 7527172400960118521908) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 936856485035114564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 352291) (lf 819741998096760862) (lf 9076861041537218084932) (lf 352291)) (node (lf 2056381) (lf 9297933718055750565916) (lf 2056381) (lf 2056381)) (node (lf 1007709) (lf 9371954901322555981888) (lf 1007709) (lf 1007709)) (node (lf 1139548161054703804) (lf 7674521149379438624776) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 139273) (lf 3457325) (lf 7674674273965792755724) (lf 139273)) (node (lf 130303739125901) (lf 1144014371850010678) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670172896167502018) (lf 7822284265248361283614) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 1071941932861472780) (lf 1925283) (lf 1925283))) (node (node (lf 26939175854089) (lf 3359067) (lf 6494001593950499291158) (lf 26939175854089)) (node (lf 11879694508) (lf 1144037459110920259) (lf 11879694508) (lf 11879694508)) (node (lf 100344827939109294114947084) (lf 6715425586424339398702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1130504672680280102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261038683465875464) (lf 116561319460880) (lf 8560081975002093977638) (lf 1261038683465875464)) (node (lf 135802102669491) (lf 1144014369366392848) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 9298122882434240004148) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 1044949473161969744) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1026915284114751620) (lf 1144003926154002462) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8389140541) (lf 7379517370382741323804) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 8265105227498765598796) (lf 2056403) (lf 2056403)) (node (lf 1040449) (lf 6789194527430081380360) (lf 1040449) (lf 1040449)))))) (node (node (node (node (node (lf 548875) (lf 794689) (lf 8707655911099364409352) (lf 548875)) (node (lf 3691307015) (lf 810742501865848876) (lf 3691307015) (lf 3691307015)) (node (lf 8389107757) (lf 9297978754052024352796) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 9372081008709192351820) (lf 1810525) (lf 1810525))) (node (node (lf 109960357789828) (lf 3457327) (lf 9076861010750892507148) (lf 109960357789828)) (node (lf 130304007577741) (lf 963875879145463872) (lf 130304007577741) (lf 130304007577741)) (node (lf 1630279) (lf 7527172388865490616350) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1130500273023090702) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398541) (lf 3375457) (lf 9076545764274534137878) (lf 44533509398541)) (node (lf 3691421747) (lf 711654505045000208) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 8264952088618760306734) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 1130517866820010022) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269787) (lf 123158389325840) (lf 8560118003799113007142) (lf 1269787)) (node (lf 100617327796375) (lf 1008911876090232848) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443416787) (lf 7379562420672666271798) (lf 16443416787) (lf 16443416787)) (node (lf 69826975031351) (lf 1130537660848177232) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 9076680864566774104072) (lf 7158066364012550996100)) (node (lf 3825524745) (lf 878301994572759086) (lf 3825524745) (lf 3825524745)) (node (lf 4362592287) (lf 7896125283639350624284) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 1130484879457419272) (lf 16980353237) (lf 16980353237))) (node (node (lf 15944059559941) (lf 3440955) (lf 6789194530728616263694) (lf 15944059559941)) (node (lf 61026049777679) (lf 1135017070347386952) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874309) (lf 9298167906335885885470) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 828747553519894548) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 3277173) (lf 7674737329858134196246) (lf 1220629)) (node (lf 64325255864341) (lf 819741997224149008) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040730823) (lf 7822338317239982850094) (lf 16040730823) (lf 16040730823)) (node (lf 909421) (lf 1130512369932877872) (lf 909421) (lf 909421))) (node (node (lf 14832345237) (lf 819744752848519196) (lf 8560172052492199690288) (lf 14832345237)) (node (lf 4362543159) (lf 1135023662652096528) (lf 4362543159) (lf 4362543159)) (node (lf 12618104422856248672278) (lf 8265096208204882935862) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310421687) (lf 6789032397843495747592) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 6789041407241773760524) (lf 13221666949)) (node (lf 1400875) (lf 900818886352986164) (lf 1400875) (lf 1400875)) (node (lf 17114325167) (lf 7527046288075924013086) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1130517864806744072) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552966797) (lf 3211591) (lf 9002758786880050085908) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 1144026463994478659) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027399365) (lf 7822239236948668891180) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 891797948437413910) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087049461892) (lf 3383707) (lf 7305703376888051138596) (lf 954862087049461892)) (node (lf 101716973625493) (lf 1008900880973791248) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 7379517383576880857140) (lf 1712209) (lf 1712209)) (node (lf 860209) (lf 1044936279022436408) (lf 860209) (lf 860209))) (node (node (lf 15100797085) (lf 1135014318951071772) (lf 7674737355146901635140) (lf 15100797085)) (node (lf 516147) (lf 9297870667660967264284) (lf 516147) (lf 516147)) (node (lf 1761493) (lf 8265060184905422045248) (lf 1761493) (lf 1761493)) (node (lf 1040507) (lf 7305577260705321746440) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 8707601870102859120652) (lf 13355786375)) (node (lf 59926672416781) (lf 918841538581725238) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663171) (lf 9371756724247253647390) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 792718755963994124) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911371) (lf 3391829) (lf 8560181044298291658772) (lf 96217938911371)) (node (lf 3288702993) (lf 1135024762163740739) (lf 3288702993) (lf 3288702993)) (node (lf 1925323) (lf 9298077842039919706156) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 936838892849070116) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782210711) (lf 100066497314832) (lf 8707800041680603316260) (lf 118209782210711)) (node (lf 30239992635415) (lf 963869282075574288) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 9371846808334429126708) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 1130533261996294212) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1466531) (lf 918823944785068062) (lf 9076734941847163109446) (lf 1466531)) (node (lf 1466539) (lf 8264925057125391384604) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 9298113886230101524552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800687) (lf 6493992579054663139336) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 7305739390291907379208) (lf 1204357)) (node (lf 819750800901554310) (lf 918828887084204067) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953559197) (lf 7822284264148849655836) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 9371954912317672259668) (lf 6510321693) (lf 6510321693))) (node (node (lf 13422895236) (lf 3424565) (lf 6124994650483552600078) (lf 13422895236)) (node (lf 6936768500368374268044) (lf 1135012670153392192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430052551) (lf 9371846796239801221150) (lf 14430052551) (lf 14430052551)) (node (lf 7852564549) (lf 1130517865209397262) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605750792) (lf 3514795) (lf 8560081966206000955414) (lf 10035389090457605750792)) (node (lf 16308936883) (lf 819740897712504848) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 7896026214343152943150) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1130533259983028262) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 139648916504592) (lf 8560226090190170095654) (lf 1286299)) (node (lf 135802505322663) (lf 954873077803057168) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443482325) (lf 8265006136212335362102) (lf 16443482325) (lf 16443482325)) (node (lf 13798700558169410289718) (lf 1071984265065775208) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 9002902895471056437256) (lf 2483134469)) (node (lf 3288637449) (lf 918829992434565166) (lf 3288637449) (lf 3288637449)) (node (lf 8523341879) (lf 7896161312436369653788) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 1130493675550572552) (lf 16980353181) (lf 16980353181))) (node (node (lf 42334217707533) (lf 3375425) (lf 7305586274501646270484) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 954875282128011340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12101424440460528091144) (lf 7527055302971760164908) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047274535) (lf 1130512368053829652) (lf 7047274535) (lf 7047274535))) (node (node (lf 3557007381) (lf 3211639) (lf 8707908120375079010326) (lf 3557007381)) (node (lf 93091568025198314593337364) (lf 954849988058529808) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040681671) (lf 9371864819434403758126) (lf 16040681671) (lf 16040681671)) (node (lf 7449944145) (lf 1130531061630828592) (lf 7449944145) (lf 7449944145))) (node (node (lf 1302559) (lf 864776894858919964) (lf 8781695110963702595632) (lf 1302559)) (node (lf 4362543157) (lf 1144031961552699408) (lf 4362543157) (lf 4362543157)) (node (lf 14430134471) (lf 9371909859828724056118) (lf 14430134471) (lf 14430134471)) (node (lf 16577896681) (lf 6124958618387998687240) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1006706695) (lf 3473693) (lf 6789068428839538032652) (lf 1006706695)) (node (lf 11745468587) (lf 1008905283517022260) (lf 11745468587) (lf 11745468587)) (node (lf 12953575609) (lf 9371720695450234617886) (lf 12953575609) (lf 12953575609)) (node (lf 17114587295) (lf 1130533257969762312) (lf 17114587295) (lf 17114587295))) (node (node (lf 918828892453707914) (lf 3342663) (lf 7231952420594004721684) (lf 918828892453707914)) (node (lf 1450033) (lf 963886881576763476) (lf 1450033) (lf 1450033)) (node (lf 13490495625) (lf 7527136367765052981292) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266164902) (lf 1044920335768289302) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080563219) (lf 3178881) (lf 7231952429390097743908) (lf 2080563219)) (node (lf 134702322458773) (lf 819750793317302288) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 7379562419573154644020) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 1071957876786708536) (lf 7986913395) (lf 7986913395))) (node (node (lf 15033680028) (lf 774708756708950046) (lf 9076689904751377694788) (lf 15033680028)) (node (lf 417835) (lf 6715389547731715719196) (lf 417835) (lf 417835)) (node (lf 1843413) (lf 8265096213702441074752) (lf 1843413) (lf 1843413)) (node (lf 2056427) (lf 9002677715489687502856) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208417415) (lf 3408169) (lf 8707610877302113878028) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 963870386754863158) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681115943860034904130) (lf 7822239229252087496734) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 882790748511567884) (lf 1876131) (lf 1876131))) (node (node (lf 10671480967) (lf 3539285) (lf 9076861015148939018260) (lf 10671480967)) (node (lf 3288702993) (lf 1144031966183538774) (lf 3288702993) (lf 3288702993)) (node (lf 59928820162629) (lf 9371900847131911159852) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389500973) (lf 1071946881670430756) (lf 8389500973) (lf 8389500973))) (node (node (lf 963870386419851410) (lf 109962102112272) (lf 8707908128071660404772) (lf 963870386419851410)) (node (lf 93696104730989123407855654) (lf 864791188308672528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309199059) (lf 9298077846437966217268) (lf 16309199059) (lf 16309199059)) (node (lf 16980549861) (lf 1044943975603830854) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274414894044026257412) (lf 963857187447791646) (lf 8707908152260916215888) (lf 88255274414894044026257412)) (node (lf 2056363) (lf 7379508363183486566428) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 9298167929425630068808) (lf 2056413) (lf 2056413)) (node (lf 1148555360443547838) (lf 8707601867903835865096) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 8781478916191355863048) (lf 1204359)) (node (lf 8486322024707295297670) (lf 963864884029186092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980091061) (lf 9371810766343270563868) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 9372081014206750490710) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3359031) (lf 6125057700878335901710) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 1144019866924638272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 9371864810638310735902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 1071941932995690510) (lf 15638241477) (lf 15638241477))) (node (node (lf 82814444134824463330082835) (lf 3309923) (lf 7305739397988488773654) (lf 82814444134824463330082835)) (node (lf 8929043885775664726162) (lf 954848888546885648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 7896071250339426730030) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485231) (lf 1130537658029604902) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 711654507528044572) (lf 7674674293757002055728) (lf 1286173)) (node (lf 9076653869361651925142) (lf 1144024264971190288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416725) (lf 7896107283534492270646) (lf 16443416725) (lf 16443416725)) (node (lf 16577880247) (lf 1130534364192292972) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 3490065) (lf 8781587002582412951560) (lf 9463472261)) (node (lf 7046733833) (lf 1008901984982138926) (lf 7046733833) (lf 7046733833)) (node (lf 12953575607) (lf 8265105201110486532124) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 1130500272620437512) (lf 6510338079) (lf 6510338079))) (node (node (lf 81000834017446539126980612) (lf 3506497) (lf 6789140490831622602772) (lf 81000834017446539126980612)) (node (lf 131403519221931) (lf 963882476215304259) (lf 131403519221931) (lf 131403519221931)) (node (lf 13490512069) (lf 7379508371979579588652) (lf 13490512069) (lf 13490512069)) (node (lf 7986798631) (lf 1130531059751780372) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 3449251) (lf 6494001601647080685604) (lf 46732801187861)) (node (lf 101716973740197) (lf 1144001175226662928) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040648847) (lf 9371900848231422787630) (lf 16040648847) (lf 16040648847)) (node (lf 7449747505) (lf 1130534360165761072) (lf 7449747505) (lf 7449747505))) (node (node (lf 10551960982613777399822) (lf 954852741669879836) (lf 8560172056890246201400) (lf 10551960982613777399822)) (node (lf 12416639157) (lf 6346391615862070296604) (lf 12416639157) (lf 12416639157)) (node (lf 14967038103) (lf 7527172407557188288576) (lf 14967038103) (lf 14967038103)) (node (lf 16577798329) (lf 8559928836122088685576) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 6789077436038792790028) (lf 1543626759)) (node (lf 15772016811) (lf 1144013272338382900) (lf 15772016811) (lf 15772016811)) (node (lf 12953526449) (lf 8264925058224903012382) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 1130537656016338952) (lf 1843423) (lf 1843423))) (node (node (lf 25839664226315) (lf 3539273) (lf 8707691946493453205524) (lf 25839664226315)) (node (lf 3288719405) (lf 1135023662652096579) (lf 3288719405) (lf 3288719405)) (node (lf 128107132035209) (lf 7527172396562072010796) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 1130494776941264932) (lf 15638241481) (lf 15638241481))) (node (node (lf 5838921751) (lf 86865915133968) (lf 8781478931584518651940) (lf 5838921751)) (node (lf 9002839869819446395028) (lf 1008901980485435408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436416017) (lf 8265006135112823734324) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 1130538758749208632) (lf 16577880275) (lf 16577880275))) (node (node (lf 15033958556) (lf 810737553727979550) (lf 9002947964452679057476) (lf 15033958556)) (node (lf 1548467) (lf 7822194192156302082076) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 9298122889031309770816) (lf 778333) (lf 778333)) (node (lf 139104664527069) (lf 6789077433839769534472) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1122313) (lf 3375405) (lf 8707655913298387664908) (lf 1122313)) (node (lf 97318390292645) (lf 1135007172595253302) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713432342661) (lf 9371765731446508404766) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 1044920335097200652) (lf 1892515) (lf 1892515))) (node (node (lf 9346855575561) (lf 3473751) (lf 7674584207470803320854) (lf 9346855575561)) (node (lf 106114751783085) (lf 1135030264486920288) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 9298167914032467279916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 1130500274633703462) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825393685) (lf 112163272884240) (lf 6789194543922755797030) (lf 3825393685)) (node (lf 93696104730988573316399126) (lf 963870381587218448) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309182611) (lf 9298113875234985246772) (lf 16309182611) (lf 16309182611)) (node (lf 16443416757) (lf 1130534361642156102) (lf 16443416757) (lf 16443416757))) (node (node (lf 125906229436549) (lf 1134996726899245086) (lf 9076861061328427384936) (lf 125906229436549)) (node (lf 4362575925) (lf 9297969746852769595420) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 8265096220299510841420) (lf 2056415) (lf 2056415)) (node (lf 8523849825) (lf 7674593206973476683784) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 7674728314962298044424) (lf 1335435)) (node (lf 7046750245) (lf 1144008874291871788) (lf 7046750245) (lf 7046750245)) (node (lf 9298023808193998979228) (lf 8265042150715703230492) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305037) (lf 1130480481410842632) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740152582155) (lf 3506487) (lf 8781388847497343172622) (lf 24740152582155)) (node (lf 61026184060967) (lf 918844288233209928) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 9371900839435329765406) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 675621316220600340) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 3482023) (lf 7305793441184017317910) (lf 12013723795)) (node (lf 29140480991253) (lf 1144000075715018768) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 7822320302841473335342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 1130504673351368752) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164998020038606860) (lf 783715955829489692) (lf 9002839867066505691184) (lf 10478164998020038606860)) (node (lf 1515577) (lf 1135019264605519888) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 7896125297933001785398) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 5239505895649074839560) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 9003056017858387312648) (lf 10000375941)) (node (lf 7046897673) (lf 1144009973803499566) (lf 7046897673) (lf 7046897673)) (node (lf 12819292335) (lf 9371954881531346681884) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 1130511267736879112) (lf 1843423) (lf 1843423))) (node (node (lf 112711552835723) (lf 3227973) (lf 9002749779680795328532) (lf 112711552835723)) (node (lf 131403519221903) (lf 1135019267223158860) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 9297969755648862617644) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 738675561106538518) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136348821) (lf 3416479) (lf 8560036937906308562980) (lf 117110136348821)) (node (lf 134702322573477) (lf 900814488306286608) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071971074081079438) (lf 9298167915131978907694) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893009) (lf 882806692436803640) (lf 893009) (lf 893009))) (node (node (lf 12819095695) (lf 963877533110681628) (lf 8560226100085774745656) (lf 12819095695)) (node (lf 516157) (lf 7379409283991684235292) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 9298059838636526469184) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007225) (lf 6124985639985762959368) (lf 2007225) (lf 2007225)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 6789140486433576091660) (lf 4765048839)) (node (lf 24741897609229) (lf 864791188510081078) (lf 24741897609229) (lf 24741897609229)) (node (lf 614467) (lf 7822230222052832739358) (lf 614467) (lf 614467)) (node (lf 942181) (lf 698139315498287116) (lf 942181) (lf 942181))) (node (node (lf 9961376916589078724614) (lf 3457357) (lf 8560172037099036901396) (lf 9961376916589078724614)) (node (lf 35737416622097) (lf 1144030866671910996) (lf 35737416622097) (lf 35737416622097)) (node (lf 12175328511995280900106) (lf 9371846803936382615596) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040960235) (lf 828752501791981604) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532435) (lf 95668450738192) (lf 7674737337554715590692) (lf 118208171532435)) (node (lf 31339772796967) (lf 864790088797028368) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206733) (lf 7822320306140008218676) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 1130517868833275972) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 878301993499017246) (lf 8560226107782356140102) (lf 417827)) (node (lf 1564851) (lf 9371720694350722990108) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 9372081002112122585152) (lf 778323) (lf 778323)) (node (lf 1139548161054572732) (lf 8559964864919107715080) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4899086345) (lf 3506477) (lf 8707691942095406694412) (lf 4899086345)) (node (lf 103915728511141) (lf 918839882200670272) (lf 103915728511141) (lf 103915728511141)) (node (lf 7822338331541218279556) (lf 7896071241543333707806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1098963530625744908) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898505) (lf 3391835) (lf 6789149499130388987926) (lf 44531361898505)) (node (lf 105564995961004) (lf 1144037463741677664) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939109294114897932) (lf 7084360467899201519662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 882796796832153638) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 153933104447496) (lf 117653516083216) (lf 8707655927592038826022) (lf 153933104447496)) (node (lf 105015777091751) (lf 900825483422728208) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879364) (lf 9371909858729212428340) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298262528114529304756) (lf 1130531063778312272) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1026919682161262724) (lf 1144001175226966046) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4094074925) (lf 7527091322972686172188) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 9298122895628379537484) (lf 1728667) (lf 1728667)) (node (lf 8523620417) (lf 7231916385199915925512) (lf 8523620417) (lf 8523620417)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1729451534465105984) (lf 8781442887394336833544) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 819749701120606252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107741) (lf 9371765730346996776988) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 9298122900026426048596) (lf 6510321749) (lf 6510321749))) (node (node (lf 109960357789828) (lf 3506479) (lf 6493920524759159963662) (lf 109960357789828)) (node (lf 103915460010125) (lf 1008911880586788928) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027736542807803314182) (lf 7822320294045380313118) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852630117) (lf 828747553117241358) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398537) (lf 3408225) (lf 6789194535126662774806) (lf 44533509398537)) (node (lf 7717953587) (lf 774704900767711248) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323589) (lf 9297969756748374245422) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 1044926383417786406) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 237595) (lf 138549404860432) (lf 8707691956389057855526) (lf 237595)) (node (lf 135801968418983) (lf 1135012667535654928) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916693) (lf 7527136373262611120182) (lf 14295916693) (lf 14295916693)) (node (lf 13798732086116386390102) (lf 1130538760359821392) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1089541) (lf 3162383) (lf 7674737322161552801800) (lf 1089541)) (node (lf 7046897703) (lf 864786796906020910) (lf 7046897703) (lf 7046897703)) (node (lf 8523358271) (lf 8265060165114212745244) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 698140414741495816) (lf 14832803997) (lf 14832803997))) (node (node (lf 24740152582149) (lf 3473723) (lf 7674638246268285353998) (lf 24740152582149)) (node (lf 91276186993368266130636814) (lf 1144024264971190339) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535120437257) (lf 9371954882630858309662) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1130504671472320532) (lf 1892455) (lf 1892455))) (node (node (lf 1946329107) (lf 3309941) (lf 8560181045397803286550) (lf 1946329107)) (node (lf 64324987297813) (lf 864777994168942608) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027382927) (lf 7896125293534955274286) (lf 14027382927) (lf 14027382927)) (node (lf 7449976913) (lf 936845489918836784) (lf 7449976913) (lf 7449976913))) (node (node (lf 12684861581) (lf 819740898585133084) (lf 7674737344151785357360) (lf 12684861581)) (node (lf 4362543159) (lf 1144030862041055248) (lf 4362543159) (lf 4362543159)) (node (lf 12618104419007622332438) (lf 9371900852629469298742) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310323383) (lf 7674476113383164837896) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221798021) (lf 3375389) (lf 7674485122781442850828) (lf 13221798021)) (node (lf 3154485291) (lf 918833290969448500) (lf 3154485291) (lf 3154485291)) (node (lf 17114325151) (lf 7822194193255813709854) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 1044920334828765192) (lf 14967038111) (lf 14967038111))) (node (node (lf 774704907278172292) (lf 3227975) (lf 6789194534027151147028) (lf 774704907278172292)) (node (lf 8781505959783715651750) (lf 1144026468625399884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 8264961094718503436332) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 1130512368188047382) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957683957892) (lf 3408255) (lf 7674638258362913259556) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 1135001672419213328) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 8264961099116549947444) (lf 5436448841) (lf 5436448841)) (node (lf 7047094321) (lf 1130531062167699512) (lf 7047094321) (lf 7047094321))) (node (node (lf 15101075615) (lf 1144003926019784732) (lf 8560181070686570725444) (lf 15101075615)) (node (lf 516139) (lf 9371657643955939688476) (lf 516139) (lf 516139)) (node (lf 15101255881) (lf 9298077853035035983936) (lf 15101255881) (lf 15101255881)) (node (lf 2072827) (lf 7674512142180183867400) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134610055) (lf 3227943) (lf 8781388846397831544844) (lf 10134610055)) (node (lf 59926403915789) (lf 954863187500105782) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728707) (lf 7084369466302363254814) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 792710508485935116) (lf 1925349) (lf 1925349))) (node (node (lf 10671480971) (lf 3424597) (lf 8560226080294565445652) (lf 10671480971)) (node (lf 401453) (lf 1135024766928781398) (lf 401453) (lf 401453)) (node (lf 1663115) (lf 9371864818334892130348) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 1130517866685792292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782145159) (lf 100060054863888) (lf 8781587017975575740452) (lf 118209782145159)) (node (lf 65424633258023) (lf 1008905279020367888) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704933395) (lf 7822338320538517733428) (lf 5704933395) (lf 5704933395)) (node (lf 16980549875) (lf 1130534361507938372) (lf 16980549875) (lf 16980549875))) (node (node (lf 1351717) (lf 918821190502998046) (lf 8707908146763358076998) (lf 1351717)) (node (lf 1466523) (lf 9297942725255005323292) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 9371900862525073948744) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 6789140484234552836104) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 7674674271766769500168) (lf 1335429)) (node (lf 1035927981531652258) (lf 918828892922937388) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16980123837) (lf 7896071240443822080028) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 9372081013107238862932) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739467) (lf 3473717) (lf 6493929531958414721038) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1135012667535679552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503794375) (lf 7822338308443889827870) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 1044920335231418382) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605734408) (lf 3539297) (lf 8707655918795945803798) (lf 10035389090457605734408)) (node (lf 12282388627) (lf 864776894657298448) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 8264961095818015064110) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960495) (lf 1071947981182058534) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302683) (lf 139646432993296) (lf 8707908129171172032550) (lf 1302683)) (node (lf 135801968320663) (lf 963880277192015888) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803989) (lf 9298023804341949300790) (lf 14832803989) (lf 14832803989)) (node (lf 13798732086115580952630) (lf 1130534363923857512) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4630618117) (lf 3408145) (lf 9076689871766028861448) (lf 4630618117)) (node (lf 7046832165) (lf 954858789453594670) (lf 7046832165) (lf 7046832165)) (node (lf 4228243487) (lf 8265096193911231774748) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 747682759421771784) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3408193) (lf 7674521155976508391444) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 954875276826345539) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12101532526851584983048) (lf 7895990184446622285868) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7986864231) (lf 936833944576983060) (lf 7986864231) (lf 7986864231))) (node (node (lf 5704491029) (lf 3252619) (lf 8781695096670051434518) (lf 5704491029)) (node (lf 93091568007182266614972436) (lf 963857187447488528) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 13624729743) (lf 7896161322331974303790) (lf 13624729743) (lf 13624729743)) (node (lf 7449944113) (lf 1062946279485440048) (lf 7449944113) (lf 7449944113))) (node (node (lf 10551816850382935736334) (lf 900805692213452828) (lf 9076861030542101807152) (lf 10551816850382935736334)) (node (lf 466997) (lf 1135030259721961488) (lf 466997) (lf 466997)) (node (lf 16577650899) (lf 9298167919530025418806) (lf 16577650899) (lf 16577650899)) (node (lf 2023669) (lf 6493893499862860808200) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 7674512144379207122956) (lf 1543577607)) (node (lf 11611234443) (lf 1008913530995081268) (lf 11611234443) (lf 11611234443)) (node (lf 12953575601) (lf 7379481342685233922078) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 1071941932593037320) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980775231620) (lf 3375433) (lf 7305739396888977145876) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 1008922871206674499) (lf 3288719405) (lf 3288719405)) (node (lf 128106595131529) (lf 7896071249239915102252) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1130531059885998102) (lf 1908841) (lf 1908841))) (node (node (lf 2080563207) (lf 89620666875920) (lf 7305739405685070168100) (lf 2080563207)) (node (lf 6936804533563976614036) (lf 900815587817930768) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448785) (lf 7527136372163099492404) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 1098979474550980664) (lf 16577896691) (lf 16577896691))) (node (node (lf 123158188507292) (lf 783715955963707422) (lf 8560226106682844512324) (lf 123158188507292)) (node (lf 417819) (lf 7084324429206577840156) (lf 417819) (lf 417819)) (node (lf 1745097) (lf 9298113881832055013440) (lf 1745097) (lf 1745097)) (node (lf 2072701) (lf 6051207670890045292552) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 6789194529629104635916) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 963870381587324982) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681079912863791333380) (lf 7896026205547059920926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1130512367516958732) (lf 1925351) (lf 1925351))) (node (node (lf 11745222791) (lf 3359063) (lf 6125057705276382412822) (lf 11745222791)) (node (lf 4362477585) (lf 1135030259721961507) (lf 4362477585) (lf 4362477585)) (node (lf 44535388872717) (lf 8265105209906579554348) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1130537657895387172) (lf 7315497005) (lf 7315497005))) (node (node (lf 963870385950048390) (lf 109955995164688) (lf 8781695104366632828964) (lf 963870385950048390)) (node (lf 93696104730989123407855638) (lf 900819985864507408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 9371864822732938641460) (lf 14295916691) (lf 14295916691)) (node (lf 16980549845) (lf 1130531063107223622) (lf 16980549845) (lf 16980549845))) (node (node (lf 99517413499013) (lf 1008895937332641822) (lf 9003056057440805912656) (lf 99517413499013)) (node (lf 2056347) (lf 7527082315773431414812) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 9371954905720602493000) (lf 1810587) (lf 1810587)) (node (lf 1148555359906676926) (lf 6494001586253917896712) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 9002839845076273135624) (lf 1335431)) (node (lf 3288653861) (lf 1008900885470511148) (lf 3288653861) (lf 3288653861)) (node (lf 12684992669) (lf 7527172387765978988572) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 9372081019704308629600) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 6493992582353198022670) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 1144021520621748288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 7896161313535881281566) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1130534357884059662) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 3342691) (lf 7674674279463350894614) (lf 10134659219)) (node (lf 1482805) (lf 963856087935844368) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 8265006131814288850990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 828759092217905179) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478020865789331144716) (lf 774708756574732316) (lf 8560118009296671146032) (lf 10478020865789331144716)) (node (lf 9076626847213796245654) (lf 954875276826345488) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 8265042165009354391606) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 1099008061853302892) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 9002947931467330224136) (lf 10000343173)) (node (lf 3825606665) (lf 1008913530592428078) (lf 3825606665) (lf 3825606665)) (node (lf 12953575599) (lf 9298122869240100470812) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 828747552714588168) (lf 8523604055) (lf 8523604055))) (node (node (lf 81000834017453136196747268) (lf 3547567) (lf 7231862348601457147924) (lf 81000834017453136196747268)) (node (lf 105015240155303) (lf 963882483530252364) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147973) (lf 7527082324569524437036) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1062934734143586324) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626131) (lf 3187075) (lf 6789149506826970382372) (lf 99516339626131)) (node (lf 101716973740181) (lf 810742494416699408) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040845455) (lf 8265105211006091182126) (lf 16040845455) (lf 16040845455)) (node (lf 893033) (lf 1098975076504469552) (lf 893033) (lf 893033))) (node (node (lf 10671546511) (lf 954848888547205148) (lf 8707746009480191049784) (lf 10671546511)) (node (lf 12953526455) (lf 6641539521041959993372) (lf 12953526455) (lf 12953526455)) (node (lf 16577650887) (lf 7822320312737077985344) (lf 16577650887) (lf 16577650887)) (node (lf 2023609) (lf 8707502788712033533960) (lf 2023609) (lf 2023609)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 7674521151578461880332) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 1144013269854871604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 869299194305118384) (lf 9297942726354516951070) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843421) (lf 1107970729612066824) (lf 1843421) (lf 1843421))) (node (node (lf 25839664226311) (lf 3162443) (lf 8781478922788425629716) (lf 25839664226311)) (node (lf 4362477615) (lf 1135023667417153620) (lf 4362477615) (lf 4362477615)) (node (lf 15638012041) (lf 7822320301741961707564) (lf 15638012041) (lf 15638012041)) (node (lf 128108541542600) (lf 792723697592205339) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47832447049751) (lf 107212987154448) (lf 9076626836764408348708) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 1135002771930857488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223377) (lf 9298023803242437673012) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 891820488761327684) (lf 16577880243) (lf 16577880243))) (node (node (lf 303139) (lf 810734798842003486) (lf 9076734940747651481668) (lf 303139)) (node (lf 1548459) (lf 7895981168451274506268) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 9371909865326282195008) (lf 761939) (lf 761939)) (node (lf 139104664527037) (lf 7231799291609604079624) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 73735) (lf 3391789) (lf 9002803818478277361676) (lf 73735)) (node (lf 97318390292621) (lf 1135007169977540662) (lf 97318390292621) (lf 97318390292621)) (node (lf 125908377247941) (lf 7379562407478526738462) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 1130531059214909452) (lf 1990891) (lf 1990891))) (node (node (lf 26939175854093) (lf 3490135) (lf 8560027923010472411158) (lf 26939175854093)) (node (lf 105564995961004) (lf 1144037459110920227) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344237589254090412032012) (lf 9371954890327439704108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 828753594659684379) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825393673) (lf 116559171977232) (lf 7231916401692590342182) (lf 3825393673)) (node (lf 101717107957927) (lf 1008906378532012048) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 9371900851529957670964) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 1130537660177088582) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810742502000967812) (lf 1134993975838007326) (lf 9076870070726705397868) (lf 810742502000967812)) (node (lf 4362575917) (lf 9371756723147742019612) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 9298113888429124780108) (lf 1826971) (lf 1826971)) (node (lf 8523849793) (lf 8560036922513145774088) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 8560172030501967134728) (lf 1597579)) (node (lf 3825606695) (lf 1144021519279570988) (lf 3825606695) (lf 3825606695)) (node (lf 1564735) (lf 9298059818845317169180) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 698136016694919176) (lf 16980386013) (lf 16980386013))) (node (node (lf 42332338626571) (lf 3522871) (lf 6494001589552452780046) (lf 42332338626571)) (node (lf 61026184060943) (lf 954873083104755784) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874311) (lf 8265105202209998159902) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 1130493676355878932) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 3178869) (lf 7674728322658879438870) (lf 14161207443)) (node (lf 64324987412517) (lf 774706000279355408) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898083468) (lf 7896107279136445759534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 882802294390292528) (lf 17114718383) (lf 17114718383))) (node (node (lf 85837127663780156267462668) (lf 783712101566103580) (lf 9076626843361478115376) (lf 85837127663780156267462668)) (node (lf 35737953558581) (lf 1144026463994478608) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 8265060179407863906358) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 5460866824533992112136) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 9076842994153359736840) (lf 11074117765)) (node (lf 10920724719606016802824) (lf 819754099167117364) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 12819292319) (lf 9372080982320913285148) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 891797947497889800) (lf 17114603743) (lf 17114603743))) (node (node (lf 95118293049477) (lf 3260741) (lf 6494001592850987663380) (lf 95118293049477)) (node (lf 96218744414351) (lf 1135019264605519939) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012103) (lf 9371756731943835041836) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 747682760361295894) (lf 15638257831) (lf 15638257831))) (node (node (lf 810733704834072708) (lf 3506557) (lf 8707610890496253411364) (lf 810733704834072708)) (node (lf 134702322573461) (lf 918828887084204048) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071978771065159822) (lf 9371954891426951331886) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 892977) (lf 1130512370469748792) (lf 892977) (lf 892977))) (node (node (lf 14966841503) (lf 1008892084880957468) (lf 8707800052675719594040) (lf 14966841503)) (node (lf 499763) (lf 7822131141761518780444) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 9371846814931498893376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1908921) (lf 6493920521460625080328) (lf 1908921) (lf 1908921)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 7231862344203410636812) (lf 9597689991)) (node (lf 59926403964965) (lf 900819985864613942) (lf 59926403964965) (lf 59926403964965)) (node (lf 680003) (lf 7896017198347805163550) (lf 680003) (lf 680003)) (node (lf 827459) (lf 666609718919331852) (lf 827459) (lf 827459))) (node (node (lf 9961448974183116652550) (lf 3539277) (lf 8781532965983954173972) (lf 9961448974183116652550)) (node (lf 4362477615) (lf 1008923970718318659) (lf 4362477615) (lf 4362477615)) (node (lf 1679563) (lf 7822338316140471222316) (lf 1679563) (lf 1679563)) (node (lf 15906726091) (lf 1130504672546062372) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145171) (lf 107214061027344) (lf 8560181053094384680996) (lf 118209782145171)) (node (lf 31339772698647) (lf 900818886352863248) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 7896107282434980642868) (lf 15101206729) (lf 15101206729)) (node (lf 68727329169461) (lf 1044942876092203076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351843) (lf 864780749256523806) (lf 8707800060372300988486) (lf 1351843)) (node (lf 1564843) (lf 7084333436405832597532) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 7822338331533634011208) (lf 778315) (lf 778315)) (node (lf 1139548160517701820) (lf 8707538817509052563464) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4899086345) (lf 3359023) (lf 9076626823570268815372) (lf 4899086345)) (node (lf 97318390243469) (lf 954868685058244672) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412634141899923931268) (lf 8265006123018195828766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 738675560569667598) (lf 1990819) (lf 1990819))) (node (node (lf 44533509398543) (lf 3440987) (lf 7231871356900223533078) (lf 44533509398543)) (node (lf 12886352046) (lf 1144052854756982908) (lf 12886352046) (lf 12886352046)) (node (lf 114912724082885) (lf 7379508373079091216430) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 1130511269750145062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 153935386165268) (lf 117660831105040) (lf 9076590809066900946982) (lf 153935386165268)) (node (lf 101717107859607) (lf 918839882200645648) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200348022960848916) (lf 9298167918430513791028) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023543) (lf 1062963871671484496) (lf 2023543) (lf 2023543))) (node (node (lf 8412526040113556504708) (lf 1144021518340046878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 7822239228152575868956) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 9371909871923351961676) (lf 2056395) (lf 2056395)) (node (lf 1024097) (lf 7305703361494888349704) (lf 1024097) (lf 1024097)))))))
set_option maxRecDepth 524288 in
private def p35564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231a991c8bb12724c8602e93208cbf00d4041465d806a021232dc65f0cba196c2cf92f506c6459646593230f1916562c9859522ca4562997c4df0a7d19863f28660a6330d841af931922d5481636c9204a65b115417f52eb8d7a118c25f92eaa6570ae493953298ce619d401245118a22140c30153278c86180a93ac4630d7612fc93a5325a6264542982d1670d631ac496152fda5fa21a28b2c68d22d11abe3c88680871b1d4c1f84387870e0e341f84487a2c6459498b87b322d61a4411282372276451c0f086bf042608441ad82b90dae4264026930522ce1abc25f87b922ba45a422d84870fca1d3446593230f11244e49c89130cc51f5e38087050fae4a82991c903126512de25b86950dad205640a88c0925724dc4955165a2ca1efc8a88225046e44ec8a393050e4a459a990c8c525894c7e0d08140a63b1b74382531b8702084a984c46126114c662de90f48f1f20d442a478b84aa0fc2330c78f0cc21e2a98ad315262f1efc8a853158d7a118c25f84950b724c4e0bb90f4a613011498453118d7e49e2987c5790b2611c48ac530d927a241c329530b83c2084a984c4cb09014c1e0d0803d0fdd4c1615d9272a607002400c869f0b221202141c593028109de141827707e14c0600480150b2a0d240a248c3918622e297fc6770e4116d62da85b10c054bf645588cd25854ab623184b925594bee0318084a5f31a7c2c892ae92231184488415982b205dc0d6915125ef11540e552f58d66167c24443998d8e019424a4397872e0f741cc52f380724bc60328088a5df24bc41552ed8cfa19c4975c5b909294ba6006800902d14b9e004816aa5cb135c04643598f321e6c0b6435586b20f541aa522f80e248ba91cc445247105c601a80830026032a0b6c171002a05b293bc79b24ed4b8e0ef803f03ed1c2e26f853a8e0f1c2c333870690f7247443d40958a8214e404a80f2a5c3091c15645898b12180a048c091018d4b7e21e8390a5bb045c0b552db8cca199c39048df906e13e445b88dea5b302b461352d78d364892461c93711864b0a96ac11702894b4e09e8352a5a3024407952cf8122032a10ac6c9042913f621b84fc92930dbc4a48899926a2262966c09101914b2e0c9818d01914b260f1824f00494b1e00b8680a58b1adc961c45b090d249648c8924a5830c241f852bf808a050295ec1e10d8a1a0295dc11f0b6215da95cc119027d4ade362806304214ad6255849f1c814ace12682c49d773d441908eba91cf24d447352b181e614ea957c461099a4ab601d8480a5571a043e587550c0511be22c846ea55324dc46152a78bde180428b52a580c2021294fc7cb253d4a8e22c8685094a11ba950c27907e14a7e3a886028ef71dec3ee47ef822e0502068c64d088e1fba066c0cd0016034294ec54d02151ea63e486450f521fb294dc189085605440d9529988761f243c887ec8fbf1f2421d863f0fda1b04207861f0fbe1b7494445d98c7e4a5a27ec24d05ea0b2227cc4f90bb213f294bc7c908761fba94ac5a52527206442b52918fe6329a947d28f1bb61fcc6ec528f8ff6200470b528d8c521f7a945c4e50f9a192438987ef07be1b9a944c7c70fba1f7c3a786990d01050e0a1800d02914a1e0ef80390d420d1c0fe408d811a0024045528580c2022a407c04508f92036003880f10194a0e3e487910fda17c43ad52819212210649a8840a4ff11143f8527d8d2a11ea93dc6970dad49e60f09278a4b7118c92d527986fe084a93bc4410fd549d62db8494a1270a04849527383c21afc10842bf81260afc0795271881a07322c5c58b0c0549be1848392a4d706dc93580f2a4db01140a2526b803605aa929c18d24a549a608b816e8fe31f243f8526588c24992933c46103be011c01252658906156c24052638d36143c23d4e978c46180a40ac815124d3a5674b8e950c054986351804708fd497e48188c0a4bb06dc0b4801b01e5496e2dc84bb0929496608c83f0a4af010c1a68144812f064c04b5255856e0ac41f852538c060f6c0d5524d8c3a137c2ae8516a47b149c9264853a47a214a928c1ab0bda0fc2927c7c90fdd493629282c8a4971f2410a86c50d921fc2924c6c9042548ee38f923aa48f078410a5245823a05a2921c11702d149063ff8d18a477137c91d523f81e20b2291ec945120948ee2ad853ea4731f24324871f0fdd48de0f086cb042948d62058456912722f4412c92f1049207e40f8892a4671f1c3ef5231927222ea917c6cb042548b648288ef928a23ba47bc835120d21de49e887691e7243447b4819903223ca915c8f7121a2272914c6290a3948862059220a44f223449a884aa40b198c90288b88fd71f243f54b4f85e60b7c5a752258dba1c0a49fc24d058d246e901893e9037206c48d522383c607941f85221849a0a4a90fc7c708321bfc3f0520b8842482a90ec81b1066042a424c8af106b24f4424481d903a20d290dc8af111724f4445521988ca119c30152178aca169290ac0c303de0a52909c3092423093420883f0a41f061c30c819aa41b108c2108d0aa4170c141b749118d3e1202405c80b1222198a442c91d110921fe4a2887e927724f449d5209915a481e4a2885290b7243442d4943928a250a902c9371221480e40e884ea403061c054819d23ff042c8fec849127a20ba8fdc6e707d6180a8fcc4e50a71) (ReplayFast.packedGroup 6 0x842107c1e1041d06ae0c681aa83ff077c0ff41fd83be07f20fcc1df03f107ee0ef81fa841b0784106447d88c211f2241c46109051b9e3e686e68fbb1f1c3ee47db8f8e1f6a3ecc7c70fb112562318494862b079418a457788ce15da0fbc1df03ed07060c781c08fc31f1c3f0447f88c211fa23dc46108f5052603681488b7b19242de44878d8e121a84cc06d26214186034932a8f5311043d440d18f920342499c071246d232e23092608a1318a490f42b78a1211fa045c3e507be0e4a001c08b000624cc2e5928481170adc8ae808b00b24264001893300c206dc041800d02d50ade00184c111950a5e03082b685230a441eb82969fd317ac29f4933800624cc00190f500b624848ae4ee780ca020a772c08f01bd2e3e00d80c69267022c490c4c10119232601b92fa8733130423185b7073111c636e87008117000c0458337892e0232045c00308e243d4464834322b2018449090b922ba022c0468083001a1edc3de85cb22d645a419b816e92630bfc90883009243000c01b847121ea22ee030808288e323248ae84711175246621e92129197023400148c9811622ec1139150909f213c1e8890d115123060318082917744ec0f0800301161d14395914722ce0aec95b486980c61ad241dc8ab10d120ae22181d28f0f0ddc1f8466189be146a2cac05f010911c604586ab08b61edc3de916b22d21d342cf916525e90cde1ad8336868700ec26692a4866f1d3434186ab08b600c42bd84711182240c49389330ec21fcc3c442f98dba47e215bc16f001a020a0acc6c10dba1a020a4c1e1071e492203cc5f90b7d000e0458fe9047a4544001805312624572001cfe9011608f48a89163228e3b9477382292276000c03886cb042624b487a846302e642e40d18343028617142e784948007022c7f482292276078411e915122c6451c15b8fe9011608f48a882f921724574355845b094605242ce84891196240c49988c51272248445d80790b2a1edc8b58003002a0024980814522d20c5c341874d0ec61fcc3c3400385f242e47f4808b047a4544114913b22c6451c22a807b22ba1aac22d84a30292167424488c9123220ec463892f1056232c4818933066e4264330829901be038c001808f02a241840d081588cc33fa4045823d22a208a489d87b722d60784108820d0d8a0d6c3309166866f0ae417f42f99fd2022c114913b03c208f48a89163228e4c5c15bd2eb21e905260458fe922ba128c114913b03c208f48a89163228e05241bf806d041a49fc463892f1056458c8a3808b1fd208a489d806d03c208f48a8837f041a0ae484c82b705323b9c772816d02de06b400d800d023a038c92a80f520c209dc0d380c68293022c7f4822922762e3c03490990012005487a931721724574251845b047a45448b191471dce3b9403c807b08aa1edc8b592f5118a24e445d88230b2a05140a08149066e06540d0925505f2418412c808f01610e060f083810d92083a5c7d0f522ba116c0458fe9094608f48a8822922761ad48b592f5118a24e445d859f262e42e40f09163228e1b3c7738ee500f201ec2ca8455171e13640228149267608341dd833724a94cee0458fe9045244ec7728ee722c6451c11e9151262e42e48ae845b09461ad48b592f5118a24e445d80790b2a1b3c2cf807b171e1364022814904261b14230866509060ddc1be820b07e214f404980f32637192c98cc4df0a71084e0f0821304220ddc92a41498686068c0a4531782e63fa235ac1e10d694c5648388e5927a23922cbc849089516262cb8588a627104c0ea530d88b211c2982c52d0c054bae1bf806d24f2083436282b90a79085603681e1071e085293fc2bb260948be35592c2a2c73fa411d808a925b078449640e981d20092498c0511262078489d493180a2013c89d90f5125b0dfc917478da61a239235ac6c9263509ee13d83f08b7b1c7c93f408b81161efc8b1458780de4baa299c5870c05122e2998602890f118c03785bd0929022e8a8848b2276022c8b186bd090e125c231893100ca125498c859d24ea45ac35a87b922d21d343c6892d127224849a2933722b242e4192934a926345440458fe912623fa48b19315011524c603793128917022c8b18487092e01c48a892eb21ea4cec8b1808b00e24c52045d163262e022c9a48fe900c644ec03090f506be457435b804b08b6458c3d987b922d645a42cf874d0f1a122c4985349a2ba121c8b1849d22b21efc9849348a68711240e5408ba2c61efc045454189be180a045d15d2686022c7f4453d8a7a17cc2a0534b8d1a15ec3b2408b890e125c045448b923223242454827926e209a9a1d151090e458c24e915926864c2634a9308a6934d0c8a85347836e05aa9a2c03b01094d0e0bc90b8a6774cec7f453098b264c22450c94511420f4299fc455060145961b49164a64b1f446724487a2c64c942435335856a0fc2998d3310d614c963df92e51fd24544992806d044a44ea987c691263916562ca930e890f121c7f49163266a1efc975933ea6830784917533fa2a2130c99d90f4a67b1e841cb533b811200dc0ba90b8a66b121c7f491630f7e135c99a5339806e020a99ad15d266a454299bc03701094cd622d87b30f7245ac8b4874d0112009c01d803722b242e434683250af611c440a8764a667102c146448188c21202998c0df25de)) (q (ReplayFast.packedGroup 6 0x37c8d7808d09a6135c8f9874723e944e6031865ca1ef239c45350ef8d4207f285bc309087a0e5282fc66503f5235e34b81fa8ad715ac9934287850e07da463c6bf0d2e4c2c10881fd123207ea0b8c6a303f9037e19b8171232249ac8fb806320be42ac49091eb00b21ac446288c724624bbc85b9085011e42ec8f980f901be0a6493991f52402235c8ed50bb89a6023285bc1712322018c01a808709a605c48c8905f24d6248429e509d8d4607ea84ac27f03f505c619b909521da023426684c109a6135c8ed91eb23e647d4018915d118a48c4951920109d242140b8827f043a45ca84dc03903ed425684a91eb00ca130499b5095806e23048c8808d099a476c26b91f509a647cc82f90ab00b21aac24b92c3118a48c49009085006e089c8e1821d22e609fc1a281f6a0bf017c041905f2322023401c9173043a135c8fa505fa0be470c15c932ca0bf417c8b9906380be147a82fc233043247d483091908a3f00e404145198a3217ac28f4939a4f2137c2f38538926f0b0c49c458f887e0e52299c58f0a65015e3b386808057015c015808d0006135c84d80632139015e04684d700ad24be21a8456912721ec41c40578006224c04684970056018c02b84cd125e1d248a4492f80b21d1c32f92f491af00ec460489380ae12140158063127a14f2414c309069d17c6364821080af00ac04680030982015c49b8063127a1cb48b040e384aa1a02070c5f10bf214fa000c0e3000203822acc5f70c0214ea236c59909050446337870081b7192c0e040578982135c8af402b811a00ac02b9095212e135c111909a80af00ac046800300ae44d426b846c80af023426b808d092e015c001915d119a20ec46392ef0d6e0164015811101fe0a6c071820701b6054487741118056044400140db81b6038a02bc02b011a000c02b91352272130c236c7472279044e344808f005e099405a889308dd015e001808d0056015c26b921280af130c03284b90cbe487c08882230536015c8ad9063011e00bc27780df1052208c17380b482231d0c8a440dd8c9e073a06dc1ad125e081a015c08d09ae00aa06ac29905f502ce26f85148057000c0158743213500ae490808d092e000c266811108b6016405981d924fe457401588c5119a03e4918883b0e86456c831803522ca197c87b8013002a036c8b6828502e2031c27481a1217600c4089846f101a1a3406a9171040e0d7c3de915281b713b4344846d08de15e4018931f217502ce3a1913c8057044402c849724fe457446288c7119a208c97788d7107600ac3a1915b21ee02cc83180db01c6054410340db8532036c39e916c8167023c01784ef01ba02cc2ac81ad032a230e32781cc80574574466883b118e4bbc462927f03b2016422d806122ca4c0401580e30532089c99688c282231d0c8af40db850a0bea015d23100ae07640d6816b02da4b74088835b040e036c406802b20be00c4824402ba40200ac85b530180c2197c831808f01ba06b40b592dd022242ec0158816a29b187c3ec505d8342050a461d15320ba230c8a652f5a292450c461905aa40300bc90052ed8d1a4c32975d2c5191205446ca52c582aa054c63452bb8b26120295bc64b087e0702946c69508fd49fe35686b722bd49f601d92f0a1df43bc87b822321e1048e1858122928b25148a991370446450293cc4df0a2d230e01792010d56230a935c0631279498e34d8660a4c31664488525d80ca245a92dc64d0381138e2718096a49713bc23752498d221b5a91bc7b90b35487e07f80f920b542763a3872d212e24f484e5213a2be44e41119144a4171b0c24a516f8e8e1cd48b7520189de4a8a8fdc7b30f721d6c340516b8be217e429d4945928a452410f913c928b089c11c9134927b0aec49cc6c5042124562f38914926f45143a3915e926b18f4385492f86b605b248ec6cb0929245e35e8494922b17ac29d47d78d321f5a486c4032401196e02d865a9207019c92e490180ce49aa47fc1e1249523f63e691fa856f118415b48fb80be020a475c6b90dad238622d92f48ef71f1c3bd47df8fbe17620cdc187033506be0c481ae836b06240da47d38f861f4a0f6c1d703d906760c3819c833f061c0cf4197830e065a0ccc187033111b622c846c88e7116423948b7873e482a0d9c189036506c60c481b0840f0764103448988b612223f3c7c50fcd227e45b889e90bb22dc42e4851916e214241bc8b7106d22ae48688ea908b243442248179156205a409c9031025237648e88dc91a724744694871923a21c2419c91d1065234649a88d0911b24d4446486f926a21ba451c93d1145204649e8810822b24f408a48d9927a2362452c945114922564a28894849724bc12548d7925e2382411c9391045137649b84dc901324dc4044663922e198a454c9150cc5179648085e4914f23fc2f248a591f61792451c8fd0bc9137646b84dc87a322a41e84873914a0f4241cc8a707a1204645183d0849721cc125411590720452003c811000d202640480069027204c0034817902e001a8b4c6770e051ac602c86b0a2cf01bc976516580c2197a8b1c4672575457602e92c4a2b31f1c946480f88c2203a8a8c46124c5451e230927ca27701b493c50f580de496a85cc6bf24f50afe03482be82470644091475b8f961d6a12bc1e304ad1fa63e487e88fdb1f243f6421183c2) (q (ReplayFast.packedGroup 6 0x929ebd3d709e213b473653d79ce213cc7ad53d5a7aa085c1168e2ea7ab3b4c1108e2aa7a74f4c11782231da54f4e77482171e0d4f261ec83eb052606440c993c9004a39e40ef8eeb04c206344cb93d3141e02ac4ac53d39cf2077c77582610c0217bc28d852b12b203dc74953c987b20fac14993cf1e164f2410b8eeaa79f18040c885ef0326078401284610cd6147439f8e79279e07ec77553cf831a09849e753d1845e39d29e7ca11279b266c4adc0ab12b5280e0c881931406280401253cb84c639829e4c66b03f543b60a981b086cf091c3e2826f21da21d44a1887f0fce0d9c154477b8c4a10543bd53c7868e07e29e2c0af03394f0e44c88b0a7831f343718602a77f078c0f082c4a77b183498f53bb82ba058c01253b984a60b229dbc46108ca14523b5c76b0ef21a029dac2e5276701ec08753b18c1a4ea29d7c837121d01fe172807f021d4eb634f9085090209ce06081aa84db09cc1e0826ca757034c2a140798c8601e42a153a9880602a40ce53a789be14729d2d1cf206212748ee53a38932129c80653a18c4e1dbc9cb539f8b6614ea9cbc41b0fb94da62b28580a2db18b49b4513f87ee0b449cb4fed9fda45b4114913e86630f34198539d8c86124c2a1539b8f3219143f653998f3216f29cbc24704dd4e5631f9393888a493a9c8c61f24654e3e364820ea71b1d7c196538b881e48ca9c4c06904194e1e16a82470dde02bc1375385890e24741c95383911a0caa9c0c69d03f54bfe33892fe8eab1d542bb524386fe01b4921537f8eae457a9bec8a110ea09aa9bdc88705594de63249296a6cf0ff418283a103d20ca49b38272a6ef1a740fc53758f361fb29b9c13121a9221e42d8886a6e30f34195536f83f24db6350869d0fc14dae12382d504dd4da620d9232a6cf223443c5365879a096c19553638ee21f729b0c69926394d7e2ee85809153082496f4813902622a29a7c61f083218fc22092330fda493c37a934ea6bb0c241a9535b8ede4d5a9acc69b090148ae915836ea6af10649aac61f0fb94d4e44c8856a6a31b14107534f8d824a229a6c21b22f54d2642888eca68b0a3434e81fca6771244340533184060db294ec66925394cae1578885113520e618282031072221415453278132079c146531f825a066a98bc5df09f54c462c28602a61b0c7c45052fda5fa13da0cfc3fd0c1e02bc09a819ea6034aec0bd52fd91ba213297ac8f312954bb635081f8a57720d441f529d8cee1c0293fc04303ed497634b81f8a3eb02b406c82d3036a4a748e1c83310b11e1e21e87870595464601c81faa2e7130c92e515f82320c52820c54f24fd24de31f87ec918f15ec97646e78d46131415b40df80d224da026c0df208201348c886e70436231c0219172a1db228443a826e918f1b9c026919101be410410d8225045245cc8e188c723e91b9e06f904121da457c37352a3807e07ea93fd32308dd457e3df915f23e947ae35191eaa4c348ac2d251f788aa19640e9515f809a464406f8229208101368fb91f5009a457a8d7c043118d013606f9041009a08dc8d7524b87e2487e3a98314a42719243f651f781be4104026823b235d459602186a1069a07f2899c8f10b413e6e020847c9f3312d495d46678d46011c241437d84ae0fc2143c6e504ad013602682bb0d8a083c333804d05761b14108806d0012083c06f90411f363e6414391f5047a08d48e1917306fa0ddc8b24287a266037c14390408ccf199c390864923e711043f651eb808e12028edc5210b6716cc2d68602a2b7196422a81d4a157164c40750998cb2174a842c04524c10ade02082b6891714bc24548c78d2e208e1a281fc8dcf05e48e144e18d1e492a263c4c70dad084e27086e680a70c241ca404da3ee037c820821300a647d4463804d210a00fc41148c7801200340059099118e476a84cc0df2082499c41148c7892e037c820849d23d61af43df86d723861a5c1189172809b014c8fa80df208201348d78221046e08b48c891c322e64264021915b2265013602991f50012037c820804d118d1ac697e8206809b037c820906124e642ac14c804d011e03d499891eb01be41042c39133050f05dc8af40538012037c8208229047a08ec11a9191238646bc8b98047008600fc8ed90ed210a12a414391eb00a61ac4899837f041a0a6415c90ab011e03d499846b181be05cc820428781be410411e91c30452464449681732265084e8fb8287210a084c06f80812081084e06f9041042647d43588823a2e608c48af46b181be41047cd8f990d2e07f435891331046231e8c8822522bd208e03688c68d63037c820817702e6470c1a290ec8427037c820807b00523e6c7cc8229047a08ec11a9191238646bc8b98213002a01c4036806923d644cc8558173011e1ac487688c5068a208c0fb813f04b206540584213a3e6084c33281fd03f60cd413a925507e20df410651f384fa0d040fb51718d9608428b2c1fd03f60d048b0c27507e10a1e06f9041050e45cc11a823123ea457e3df91c2a2bb193c0ea428781be41048af91c3050e4644114822122b9457e06f9041046e08f48aed1af23ea09fc46b428781be41047cd8f99050e45748d74287850e09fc0fd92e30cca199c19a821324aa004c107825706fa0fc28aec23b23ea1a5c84c81fd22660d148adc17321d90a1e1a0828681bf) (ReplayFast.packedGroup 6 0x11a434484f30a3a01241338ed900863a8c234818d0bde17f403b81f90d423cdc2cd857b1ace04b46114077807238cc02183d907ce01dc2548f2b0f7e1ee41a9407780863a8c01c8e3308b2009c0c6846f1172061454c8c1700ee0284656418580863a8c01c8e33032206340c7817302f23b0478c92e902d60ecc2e381ce809317bc30084690a3a02c47328f2f09e6131c1ec83eb0526012401c80431c663a8c0c284c982f23c620c2c1851d460d1c5088cb6830b3a8c23485ef0bfa3cdc2cd8a02809317bc30084690a3a02c47328f2f09e61a2426383d907d60a4c76c81851c66012426e84c906921f849928f3689bb38cc76c82311e311326279818f188a06340a180810436335477992431d82054c2e18ce0830b3b640c68bd3004e00dc751812d031a07b4431925f030a11ca058c4c707b20fac14986010bde02c473c84c90a3a3d8c26e8e4b00723a0477586db1042266c7bf84d5045e3e224cdc10509de2cfa410cf71031a208447ecb3d17a202ac66a482189361ca69728f888db702c426384dd1c9600e4775822f1f121a2e261808c8acf32e47bf44dd81620f641f5829309ba08ec7c444dd845a3bac34b8221046e07e47858f490d7e0ed498544c9808e00ec775822d1c9506160978bd28227023c07b80b481630f641f58293098e1324089872904ca18042f788fd0162146c72184f11cb902c608983d907d60a4c26384c911fa38643948265004e18040c2818d0bde063c2a280b108d2116434484f30a3a28345e98c450cb214ac6718e1f0c6a1834329808f01ee241405a8821104a149445e8e3f08e6283c4048567114a1b6c26e40b187b20fac14984c70992044c47e872904ca009c4cd8e3b03ae0114711868b0a4a38fc22d8a0f0a56387c04780f70161283e02c852b1c3d1a2e345826503da08ac11783271c6e391c3dd8e52816302c471148fd8e5218042f7803b0a3a23f44cd8a0f197306340c78cb8941f00ec01b8ea904ca4f5c1178a0f1ebd23f62f786010076147401b803904ca13cc43088fd1d5e39760828b3e91fb13cc2f786010a3a0f641f384d30a4a3354755849b1d661ee41ab87bf11f932e632c81cc90c300ec01c803710c206345e9812d025e32dc3ba8cde941f00ec01c80370f7221860c68bd307b217bc1f385fd06ae166c65b813519bd1ca670d803b007200dc7408e61045e39d43dc8e5d1cc239b41ec85ef07ce17f473e83570b36283a089c113099208ec73a86b91cea0f641f58293044208b411b8e631cc239ac9858697076a07e2089c4c9098e1ca465c8e83022608ec2958e8e822708ec0898f5f008e217e1168ee88163217c4308809104a049c0584113820212740894e838a4a08ec7b64e7b8a6a136265cc7290e8208ec7bd4729845a1ca2656c127101128460c6812d17a523f62f786010a3a0f640c685fd0fc2166c47e8cb717a6339466f875f026a3ae247ec4f31e7a3da475483250dd632f2394c72900ea4f5413284c707b20fac1498601032217bc2fe819324ce010c34b851d046e23f49e3859b04423bf47508f1309e6280e2bd8cde91fb088477c4729846e132435c810107b20fac14981910326037c985872924ce497485c83b5092e3a1c79e811389e6044a394c7bf1db91326263800f00220f641f582930c0217dc1f085ef07ce17f447e84c9058e280c116823b046e1ca47768f8d1e9a1a5c35f86b50d024f1c3ad4a03898e1ca45014a0f8af60c9c65c4a039c9e280c11792e51f19280e72780391dd9266e4cd8047007638aa4cdce3b00723b824adc37f25d11326264895b133638ac9ea823b04221afc774499b92b613249ea822d045e084435f8e4692b713244ad8e61045e085c73a92731cc5256e2f78601098e00ec28e83d907d60a4c2648e810076256c4cd8ee092b700ec117821712b613cc7af92731df913262f7860103260644933851d098e00e41ec83eb0526132470d82211cc6084435f823b1ce9132613284c9133713cc4adccad05b22cfa264ce3b04423bf410886bf04763d7a263c3d907d60a4c9ec84c707b20fac149819107c2064c2648e831d02283c50182c703c200944ad899b0e5239ea4cdc18d2799256e740818d1336256c73c4a039d02280c5088601032217dc0c9829f03c2009423185429d033a049e58e789d07132426383d907d60a4c300819107c217bc0c9851d08c200940f082c714220a7c5018e81279e39e2740c26104ca3baa14fce81053e0a6c7874e818c0217dc2f785fd1d020a7474a4a118326063c07944c9898e0f641f582930c0206441f085ef0326063c7978e651e663b6426482670a3a118401281e1058e3bcc50182a501e63a0a263c3d907d60a4c30081910bde064c9e48f2f1cca284476c84c90a361474230802503c23bcc33a866d043a131c79544c99db2099c0c88193141e13c42798f271e3e118401281e10cda3bcc23f84c927bb086c7194a119cca3cbc1ec83eb052618040c8818d0bde064c0ef9267004a147478f84f3142226cc0548974a79f398c72d8e610536098c50153c987b20fac14993c927ba0f849e782c5279e4f7c13282db14054f660c8819327b14f769e483d907d60a4c9e786010bde14ac28d93dd27bf398c10b82231cc2235c73a53dd8322064c1328a0f27ae13c49338f0327b7085c00153d983f6077c3358024941f06440c98a0f1422)))) (q (q (ReplayFast.packedGroup 6 0x2cf254dc66d153623ac2528f889ceb019401d8eb9097219b423f4e6581a6151430080990bee399473a80771cfb01c429d4e759cca034c2a286010bee14fc06985450c0217dc15d8e4f0a75399678582251cca1efc7a44e718c7606d2732cf0b04523e22731c193031e017c0794e618d8e125272ec6010bee393c29c4e5b8c0217dc0468e57898214e2727c07122e138fe71f8e4f01ea03e47214e4f9c3603f47384e3f9c3e396c0818e8a850706440c68282988b06340c781ca953b2a74779823b1e0d2a7611082291e55266e032853a92b70ee422b4921846e3be214dc077001238cc14d8e1f00d2266c1ec83eb1242266c03b829b1c3e01ac03480671c5e38cc1f583e1043e38dc54e8e4f058e0a743da895a953b005c00c86b91cc92a6634888ea933701dc14d8e1f00d238bc4cd8e3292b7389c7178e3f0bee0f841f385fd1cae0e6c2df859f06d2343214dce3300ee0a6c71f80711c5e256c4cdc2231c8d256e7198077053638fc03887bf153a38ba490c29311ae4f52430c4eb1149156654c8e468a3f06340c781cc853f2414329429b890a034c300818d0bee063c0e686590a750986335866d004901de4908077031a063c0e6855f011901de024829b053e098403b895b1ef501de490829b04c20a7c362807700924c2c28f869d007207f411c83b51e81147e130899b00ed098603b874700920a6c30085ef1242078475c8517053e256c06f80770a3e0fac0c883d903263d7c277855908c6009401c8037051a3ba4759826110c1256e06f86010bee256a28fc29b053e012430085f701be147c73a895b9cfa14ea28fc07705360a7c06f892103c218040c885f70326147c01c802508c614ea28fc22f1cc10a7e28f89210536078403b819103260a7c7bd895b08c6009401c899b845e000a14fc9210536078430081910bee064c14f80391cb90a7e03b89210536147c14f86010bde078475c851707d60f641468c4513363d7c1178ee09cbb009471dc4630a710a7e12c8e3b053e3114130916e988b4f44730451f8c0224842fb868b0a710a7e738826100050a6e1f583e10326063c14d829f058e03ca14fc29b1d2a311403b8e5d1d061d1c7b6429b87b20fac28f828d124201dc0248e63053e3aa473f822f1d1e0a6c7834e7f9da60a6c73f4ea98dba18041ec85f70bde1a4498792a70e0614ec26e92ac9cc701dc73183e107d60b1474a83d90a3e0a344908049031a17bc755866d0cf628044ce8261015e3b8c51692a71d524ab2755c9211d563ae60c8819308c200ec0124eab80ee0fac1ec851f051a012430085f70bde145c9e9930f0a7d398e28f8e6300ed3aa626e87029d2b121428f807712b63a0c9e94b3d97162c440578b3c9d07012436e83d907d6147c14689210bde1a4498792a70e0600ec26784dd26b1398e73182171cc1147e28f89209d03077c01c80249cbb0fac1f08193031e03cc29a82c69c7700e49ec4c459e06248428f93db00ed248665c8c451c86248403b86010bee14e429d822101be3c0a622c74900ed248603b89211cba391c0c9819108c631140f08025045a3ba40218eb31c7605cc7664e3b8326064423181e1004a08b477480431d6624b471d4e7d8d22118c36e92bd0d9618042f783e70bfa4d0425b87950a2e1d6c3b387009cbb1efc72e41cf831a063c0e74e5d988a39749a04e6d82e63b2272ec3e107ce49d42c38394988b39747178c4500ee087c735c7bf1c6d399634883e70bfa1b7434087bb0f6a1d6a72ecc4500ee088411b87bf1df1394e3b387dc988b24846224e3b82f23d12711c2371e8931167238c4500ed38662ae81cc99ab08b411b8edc995b0ed41a945c387b217bc2e14c4584423c1a54ec21f1c6d1aae2928a990952128c3554a999c7e126c71d4a11942212a42558f5a9423390c2528e3a92b718042fb853892431d1403b46db845e38aa355c5251ead12260c8818d00860502058c6dd257901de0588f2b1cca063c36d89211e461aac03b8e33007600e478f8ed9093608cc10e8cb91e323bcc79388692402256c79c88b91d824aa402d859f091101de11a823d04523b6478c8ef300863a8c0c7895b00ed248636d80b11e562484719823514223b640218ea2942308f41148f191de624b403b4a0f8322063c2dc816a941b08f411a8f1910463b6236dccb90db5280e34d84c50a0e11fa36dc0b11e5606440c986db004a077c0f08ed9043a3bca36dcf2701623cac73286010bde11842318f1f0a2e12942778a9d01061362058c0490c0206442f7819301621b6c01284611406145c33c869107b217bc2e18700940702c40c280490d22208626886d68db7012434883eb07b217bc0ef867b051a171e38185c38f721f7226ec76f0fb9132624b86d6830b06440c99328816302c4719800f0022012430085f7030a3c9c26484bf09ba1ae429c44dd8d220f9c2fe87311e661b748fd44c9816238cc0248185249218042fb86b90d7a14e20c2c69109a21efc36b8f190d7e089477940b181620124348803709ae1b5c35c8184898f1afc36b41859e663a8c78f83d90bee0f842f783e70bfa1ee43d987bf1e6e166c9278f391e320d4c2bd87e5064a35da058c03b008a38cc75187bf0991012626380b100923c7c023803b1db238cc11a82311e5602863df8f1880ef05cc76040498162399479784c707b20fac14986010bde) (ReplayFast.packedGroup 6 0x38aa770cb7d1cc63b062a7810a9d7310ec7458dbb088a344c2238c7716fa03642208d85083e1814310861d0c3e30246da8dbd0156101c0ce8847240e3ade0a881ae9d67185c055810b105a20bc90388d9262e06d2749c43b1d2638ae7158e8b1b7618fc755c7990fd13a4e21d8e931b6a2df42a7843b088e31dc20f84451a262df406c8db90c7206d442c88331cc63a5603d810c9c5710ec7458dbb088a344c2238c7716fa0364220841f0e1a398c2e48db90c7206d442c88851c560aba749c43b1d1636ec31f84451a26111c20f84df0c3a15747498e9524f239ac3868e631d463aa62e48db89d4731dc5be80d90c7206d442c8885055a091c66580c5039539ae735853e9d2b0f8431f87c90c06160c9ac4e938aba187426f863f088a111c1f087c900160024079853f0e164e7c9054589808a16249ac4e8f8dfe4562745c44708763a0a743c7130d013a0e32781d29cff02ac0ce4e6ba5a201ac29c46af8f2e1aba732cd85075205fa731ce6305be0b845be4e63969e344a723c44724b538ce1e6842108960d761ae82a69c57344c1018d848a1f137c30185050a7d0dce280850f0c050dc61b983c506e1388e08c921e88db0114236456b8c46137c2b54cd599aa388c11d8229213d388e8548221214533567d68faf04463ed225bd097213e086c7d741938322064c25b4a0f80de283a54ec55b0e15141e2838700941b017c29d485f80324b1a061c70101861c0a36dc131025e2c2a25bc1df007e0092259c68508dd0a6e25985071195028602484b701420a6c54e885f133601dc03880a10536217c4cd8077153a01a436d485f90be3cac11a8ed890bf08ec42f46db853618042fb8a0d0a850a6e0508729053638cc723899b0db528360508a9d0d8a335489d8a0d047608b47668ee90d3a266c03b800903fa0d140b98eb2941b02847608f2b046a3b6434e899b00ee002450681731d45335666a823d04763c6266ace231e5524861da816c814302844cd87290536335435f87bf1c5624847794e2b8442089478c4cd58142266c03b80090d2207f43df83d907ce1ee41a992490b9e12224cdc03f1335028639480a11c6638ac394822b1cd502860508ed90f7e3352050c231045a028272ed3d51de64f7476c4e4b808e159a25bc0490e520f641f38cb91cca392c34e85670502010c0fc83530f7238bc72e84b69c5f398c7238e2f044e38da25bc6011972392c2b380090bee12da72dce8f047a3a1a725ce6519721ca430085f71d0239747258e371cb63a0c7234e4b99721ca47328e811cba18042fb8e4b1d0639fa725ccb90e5239947408e5d0c0217dc7258e83953612fc29d4e819d0238ac71782191c6d0a0e02282829cfb20549a54e639cc639f2740ce81046208947694e819df2086c76e4e7f9e8a08d476e4e4b847a392a73ecf4504523be273ccf6d093a3d7a731c23d044a3c1a72dc233047a38aa725ce4704623ba254dc6bf2491266e34e828903f51ca69728729133600e454d8e4b1e8a3ba410c8f069c97392c11982271da5392e76e821d1df12a6e004803500ee49ac65c8e5a93371ca47258f451536266c774821911823c1a54dc7291e8a2a6c795821f1e0d392e3948e4b1536398c77982271e31398e11c82231df12a6e0318a9a9c971ca44cd8e4b046608744608ef89c973b7411388c11da52a6e32f8076933700e42b347298e5200d40048c4508aa01da130c19103260982394d0bb010618042fb85fd80be266a2b3c2812701130e3df8352830b0fac1ec818d03260324066803f051d01262b386010bee15140c2853b0bfa012473c8041098612e497844c39c96130c0c285f70c02151429d44c3830a130c77585450c0217dc116821b1e5e3c2c03884b68bfb15142f786010a2a06142618eeb009239e41f583d90bee17f4965828f001200d4725821b1e1612de49e853e830b130c77580491cf2151430085ef0326063c73e8f2f096e01ac0c280f30a2a0ae49658f0b006a398a25bce7d1e5e130c7758545096e017c72580690e5112de30085f70326063c07982bd0a7106160248e79008239f479784c31dd6064c0c7806b01e6061415c8f0b096e2a6a73ec4c3009239e42a283eb07b20b3473ac28f0bfb18040c685ef0326033406380410a29130e0248e790a8a18040c885ef032600fc2618e750a8a18042fb853b009239e401f818d032617f4797827f018d17f602f8e4b0bfa08847854e7580ca392c2fe8f0b009239e42a28e7504fe088479745fd8a8a18042fb85fd00d239f273ac03f0c0206342f78193019e427428a45fd809239e40c9803f0a8a17bc30081910987499c28a92ca8093151404c84c31d2617f478580691cba01222fec5fd1c9608941108f491e5e399622a8c449cbb0ae4034893d1cb9398e10d8e4a8e53086c78545fd89863a4c2a28601013217dc02f8e6300920af415c8f0b0a72118c2fe8eeb043a1ca254dc21d1f1117f60c881931d01130e7328e4b01a6151430085ef0132146c1f5819107b217dc0c9853b0a7e118c0328e751ec613bc2618a9b0bfa009401c8294898715143008e651c9617dc069853b09861d0c7c445fd8a8a18042f780990a36399472585f701a614ec73a8f6309de0194231853f01f206441ec818d07ce17f40c98a9b004a00dc01c8eb71dd639fc7c488eb0d263e5c1ab859b064e15ec6b34e7f894a)) (q (ReplayFast.packedGroup 6 0x2bc40ea818d288a1fec94793ff088a246490893d71b5e0c0c21081d31d2603443bf8799258e38449f0815528820dbca24c89510794b1e22292c6a883049409d817b01ca5102a22c3b108920bfc7fd81d3288a4a3ca23c79b1d255116a0e91fb22e9510e69482031b3d51060a58e46a87f1bdc340543da5d222eaa1dc443242150e621f839102960602a1bc85901b2221415353c5a86e0f3415382a901a61f949e281c0a86f0dac1b6814b0fca070406982aea86b1e840b28394a86705441b751718c4e45c2a18c05f01b5505e9a89416a85f18ec94d542d87024d44499820d271250ae0368078a85303143158660a82f24cc9c4853c92330c249f489190f96505aa13c037069d509669e8ca51d6e36baa11c011028150861858117069d507e1858350a83b4fe46d7537b8e224deaa0dc597032d50663c79208a82f0c2448c843d0f9a3db2a0ac3c10895504e7818e0a90eb02a40c3887504d2079c1a7835506061dd44508e0b108e3c0a43ac18710ea21f4450920306063c0c1a994118eea382a9e7d3cf04d1503e36087aa9ed310447b4834ea58f1c6c38a92c6a81b1dc4797540b813202b40d5862b1c01502626f851d212a47aa372c54f1bf5039e1f88e470dca039aa03d219251150160f38350a807111438d82c70d921fc26d2ccc71e06369210ac4470c9a4d4410a87f0a80302ac8ff470f84921c3c15653ff8f921f1c70b53fda472385a9fdc3f91cfd4fe61018d3c8f4f1e9c08753f78bd217e428e53f583ce0d529f9c7990fd94fc60f292f0a7df13cc8d9531f8e3e4c7a9f6c0d301b54fae3e6825107e14fa620881f10ee60d4295bc189240e21fc95b88a0a41318ec90453e799ee3dc461e53e58f36484a9f1c885055d4ab606292ac97872f0c06c8be4a7c307c43b98354a7bf1924927521da43a21629eeccb11ee22f929e5d3cb198d23fe07688fea7b310bc0da40e981de03a29ebc19106164842075c2a7079a0dd2072c0eb01c909ce09d8272a7ab0ea410193d3a14a4e248ba53d183de020a9e7c1e7069d427606c842f21394f3643d884ca7973dc460153c9a5a2002496740e781ce095a73ec74d1cf94f1e09b813b00494f160a58370a75b009409d81f5069d4b4e20992d2a72f10441f2833b051923fe0738024842b085447f80691c8d4e4612283f0a6e30f941eb835081cb039401253659b52054c6385347861a1d6a73ece7d118d4ca61a88353008607ea45ac84511694c96186876925054c7e22287f1049a03c477e814905954bc61858024a5cb1dcc3e052c788224844911830d0d014ade1538365035d4ab631581aa8f4f02640d547a58f4e1e92876c25300490a46947829121d94a9e16392630591038e91180e307e14a5616e82e9196149d601f88d6a4cf05542d2526380d24c2a92dc30d07e1482606c81b49beb30bc73f8df49c77119471d5161a412112a19ac411066a4582921c041090547d600d816e8523200414850a38c921fa2802c05f1c8d0a461da8d8d05e201ec1488cd106021bb480287072472398c2ad8d17041e080c8bc81d30e863a4c3da917aa00b0ed46c6900503a63a4c434917d040648e468b4291876a2a1c5458291247247d437b86fd0d5e428a8facd8d1a2e080c17f807b05e237142a78e63041e3fbc436c4d322f10a4603d82f1076a36341ce923905fe345c10192010e6e1bac1208dc510da0a4441a91f518214806802917d23f7018c10651f59e32173c6e64f7f8c463dfa8f9c33507e11fc632684470fe145c609e81aa8523104431580c503560d14148516f8e361a023d2c7a50d0143b66bf88011aa9428e74981d2a13b18e40da50958ab61982820c417018a0a4a75bc0d91d6d3ed638a82129f5b10fc1f84f9985de3e5e1d8844a9f1b00fc84a4f8982ae18e40d94f7f83aa3dee208813d018a06aa7b8c61927513db63408f6304160e4a7b4c3e505293d8e3ca879f0d01163e184858e9ebf1d743ba87d30c2238327adc6430a7d3d5e05693b49e9b0bbc2254f49885e47d2508c55520811aae3558a109e8b0ff49b24cad8eea32b2783c69f1e0d3bb626f8eec9e8318c490b4f3d8c7243b2270c3ff263d062e0339346805b00b4270411583160452125c1db04953ce62018f229e1f18f47874e8b882a3a2a732c4071cc9398e3248e629dd3187477448c78062231a470c0451f31016e02d88e09dfb192c77e4e23867e388a236c69f08d93cde023909c9e67103c9c84f2f8c5a4e5a48ec0711239056621d929702b21fb2795c1ab210a4e9a793d37104d13c8e30b93c49e3f185c2cb93c4995b0c2409e8cac9e331844097840703353c4e31f91f29e1f137c2ae853e9e170fdc174844a9e0f11ec31593ac9e07184c9d44e7f8c2e39fa77ec44301e20702776d2630a2d3bae2f681aa9dc7059495b4ee1a52a06ca75cc1b523860432751c63902a606ca486c2ed12193a4e32684470fd93a2e3b887da9ccb18640ce4e638e321e5c3f44e2b9cca111c21d841f088a38ac6dc8eb91d263a2c6dd863f18ee344c5be80d90c7206d442c88331cc63b8c770870d1b6a3a8c7744e65888e10ec63b841f088a344c5be80d91c5636e431c81b510ae21042208d8502ae3ae47498e8b1b760f4c04c8ee91b6a02ac60481ab024a3992774c4df0aba146a771ce631a2631dc5be80d91dc2042c6da854509be39ac28d4e2b8876) (q (ReplayFast.packedGroup 6 0x96418b83b51b1a01ec0f6909327a2009a74cc061200921b61dc8da890c7153c27d41ed80f63a64849402da40e50ba013c2d90406424c89a808d0cbe020c24b9069004e00ec8bb868f03da218c92f802d10d9424e16c82031fdd387e4a087d29b53025448c90a71c3e36a484981d327fe0c245438a8b04221b24a2d8394a127345c16c820f041a4e2435f806d2126036406d8c7e9c3f24648538e1f1b1a074c1848391150e2a2ca324e1f9232429c68b809504060b6470f546191fe036a853c0952087104422b4faf9f5e410c08190a6a8bf508471c82391c9151762f394598bd6150aa13c07b075205447ea50939f5e424c85254219c6a3c7411e8f2ca7ff01a4a30532d9f5e3e8c07c9000a4a3137c2a14da980c636a2854cfaf27a6424e11e90a89ef7156c8bc4eeb8c8614e274cc0612861396e1018e1f875245d26d4c4112672197c04181ef069e0f94146494b876a0834036938901b6074a04ad32d01290cd6208833504fe0d1477541498c4e3dea04ac2a7129607846d48309029202541ca86c90422006403480630f36387c18484111cb61eb49f580a11ed24a443e880d91d31387e18484111c3e517a72dc30928b9387e7b4929101b2396c70f40959b520c240a4894b00da0e3c9398211127a0734a2c818d0ce6393c0f082cd08221f0404a925128424ffc9649092a4a30634208827f04ea0d349284095839a0634036814b01a60afc48092d107e2190c2f6809503561514092807b02fa0434421c8331085424e012809787e217fc04b4149929605246d4894b05fe070c849818f061210441ca86c9042200540048069038217d41f8827526e242861a787750281424e6d4894b05fe0a9c0e1816102ca0e3c93987c10eba1dd43f98e13187a383430c8f19025e51a20a4ce9301a2052406f8e469b53252c1539351271e47ec9c490930fd63da494880d91b51424ea31894a9b5351ac03d83a91f61252e153894b1b520c241c98391288a1e543d0879f06124fa420881cd031a4fac42f816b284e008c7b1508d82a243f2845c05f2116020a043c05f010e422e00580f29b53252c166841121421f249cd816d039a0634911947114e6343c6388da928f610bc06c807b0c72054c8488eb9211a086439e9093211551c620887c9039a0634911939b264a51f451b8c551a6e01ec1d4815108563a8c42b88411d0e51c40bd547da736080ca3e8151075243f2a3ecc9f0752055487e50a1854e252ca358f6928da080c94880d9214151ee0c6939b264a1f243248e87249e4f842988137027a0694a3cc5770c0551de3869378a8e304949f054679cca47f40844e878c92398c743924e92970a9c0c79467129551a69a49368a8cf0c241c9841127d651149f49427202e3d8aa13c7f315f1405e3f98afc92970bfc153946700f6343c1d481c317ca405c4a58f698fe634fa4a5ce931ed21e64a13830b1295405e51b8a350fe634fc32693251d261e6469b81552602049409793e11a6205643ba90130fa2405a980c4072602483aa33d46705fe0a9c0e19471180601ec166947928d10cee19d83f0a8d31fcc6d88e9301a2391ca34852b201e1d0c3d99010a8d3034c0688e93080e29c453987130d5e51dc9f093e902ea0c2c9079469109a365c4198555021951e60a5807b0fe636c474980d10e2651de2038a7114e61abc9f08125241e51d64259473908205f2a38d46728d951be44a8846a8db01eca2b546981a23a4c29a852b11fe01143d984d8a8cf023417f82a728ce51a47b4946b8fe636c2a33c08d28ce51a6a1380610616172c0b7546784064fb4850c08d0752428402f8083267207bc1aa87b909a646143a191829ed3063c20887c90c9a3a4c723922300be020c32f9339002207bc7b483550d321d3c0ac542788220184a138082a8cb0584a2dc15b28b60752a13c1ef284d518e106938928c301b406d545fa7d651769f48f62a8b7063c2089459259200941f880b90bfe06dc04b5459882207bc09d834ea8af080c1d48ff0a8a74a3c749879b042951161849456a8231c3492753ff817e51124a5c06102dd0a9e48c8dd9077224646ec841128223294a298309086a115c16682f51a7a10bc153863b24124f8c388885b0402252c1c9877f0fcd0a9ea088ca5123237642089453086a115c17a8d3d01b210bc166830927fe385c3d48e11213a216444282a70402515e3cd8392854f0abc1538725048a02841f85453a822329448c8dd9082236bca298457086e34f4a0e80d928ab0b641d493d2a8a750446528daf085624646ec82cd05ea34f4a0e93e31c2e10ec6528daf085634f49f193f31c2d4f8e06c92090e224f8c42c53f381b210ac9f98859110a0abc38693dea7e7036484e81b51c2218bc9f9532b8c921fb4927877f0e1a4cac9985451a6a24e3c3f5541195ea2bc448c8dd90822063c21c845705ea070c61d807b28220c249f593e91ec60e541c9814b02c205949398e110f821d743ba8e0b025e184c0be936911ca20faa08cd3d1b5e50741d4944d1c2e1c44a08944fa3f64d4480a54119fe2192ca08806100be0702a08d339010643040f7812f28220d52a26cdaf0752507474982151fe21e647088155052e43f2a25c00d02dd511620881a101724bc41a754418026032248cc44912324a3c0e992118f6e3a4a508c68f0066284248cc44910020ec403d82f315ea) (ReplayFast.packedGroup 6 0xd4c1f8813921d9496e3e5925aa86f50dc16453b98122031c0098253277250de16286c526154cb620a9362a5b30bdc5ec80ab19c54a5606c9436850f1fdc608409381260a1a7d7d223252903f69968faf01ea03f483852958c5a06348b694070dba03420f6c1ed281a537a841c62922b21bcca0342f781524b620f6d083076a07b2148ce99010909ce315841304e507b6a7094e5042a111c01394df03864a5420982f7052233d469e941d1b5e01ec0f68fef2672197ca0590688523009c84194e129be070ca7294e705ee085440081c3062e0a446c654e79002345a148c07b0386424c148808ca9cb537ca7081c3251d538e67b87f719a1538684183b903a5537e84194c787720752a58d4c7108d529e2b986029dc315940a98ee0a93f215ca29c84102fd3cae3158413281242547958350a67714fc29e84e5267550d621f9434a5475374951834ea7f3315469f942f1a1d420ea588413031a529c3e490830c5a45b4a4f844701a2488c36e9406a107529c84181d3288e514ca6f9083294e009c94a82fd03a608546d783a727f245d2a6fc80128a54dd62209374a9bb0d3c350835291bf237c0875453a94e009c8419295293e0bf468b9453288e396aa6dc6d52449529ea58940d294d536621f8392a9af0ea46c654c380de05baa53d083251d4f3e209809903424f3a7d6c3091f59528e3d087c090b7216c9045295a52a528c68b549f83a6420e841940d2961420e01394b10826530c841537b81b24deaa12c6150dd61f4a841d4b10386420c9ead2911949420e01394b10826070c841537ba6f64822841d4a70ef20bec22b841f086a527c12380d9284a4f54a35485b90b60f42836c3510d3a4ca2378c0ad0de2420c83e8fab044e230483654d590ae21040bd54d3a4123adc6d85437840631c2a12cca5284a5074a1b54d188ae533e21c81cca9470b741698cd0a7234e44a5154cda79a09baa65c16510d94f16218887f112a4f12a64c44903a9528e201835106a6079c09294a2a80b02a4123826890eb02a4201818710ea04940cb8847109a228443d8303280a09a2a51d4a3032d4fd609293f4a98f10a443f88950c964f12a62c0410121530e21d94aea9831eac2dd94bf8c8e0702a5ec3a9297701ec0bd54b98bc61692a58d4b103a952de96880090121504e7b89412a96b02ac827548b8ac6522a311c6230a2952ce2aa810ea963073421c8027081252be17d8456a95b191c0b281c086bb1f141ae54ab885210c46d85411885e481c43f81b5055a18bca0854a98fe630f2a53ccf5294b1fcc67b435d86ba4822a51d3cd04d10d7642a8859102222141ae54a1846645ea70fc8511c3d527e7b48d3ca83350647b8549d885e10c4653549b99ea02a461d5499987a02a467b54979fe23f8c1198ff6a92b061c42754939a7a2f9465893dd292302a4a47c84d10f609b2a44c84d0152091c43d82688ef30b641728cb0804f009c3bc94891e5d52363269218a91723942c054898ee2009a3bcc77903a9521e2f18580a90b1594a41c6391dc152068fe810ea5774aec0c154718c2651c2a20c65f006a5102a32d3410a854d36a329149269a400aa32d465045208d489a547f8ee23cbc0ea547d8c260fe4a38c12f0335501e3e38e9301a2193436094069cb7396c6c6434d88220d3414481aaa8d310dc22b427b8f8e10443168f2f22da0d2419c827b035550c645d9431010551967f2821d1fdd1de61dc8778a8ab04bc9b4477988221de4a11c43727a30bd422b4d2982963bf219fc4111d1e1f1c19f4779804e34a4208843b08ae51943e384110876063c91181c30c9a1de43bd84570ee23a2c9e8932505020c2c0ac942306a934a6a34843928aa009c0e18d2906124f426cfd339006e00540a04d29804e1de42088e8f0ef61f1c0c79223059a1dc474593d10fba1bd41408285061a0c2c2f385eb0c0a0d5409281410022002401b80450d0208346948d9f28e201ec7f3947ba02208747f854718d761ae403d9019202a51b43f28db09b3f51c43e0879d0d8e05bc2e981c109b2034c2a2807b075204346018d9f105e20d403c54718da61ae435e85610a7134a66878d2917ca01ec1d480ab1f4951a6a2a9465804e1f1c2088e8f089e073419fc18d0c5a3cbc8b686f5050a1f5c19f81aaa8ab1044a2a843908ad516e3628720a8ab009ca13d40d03994ffe324924f0fda1c4c3d2477988221de437d87daa7a310443b88e8b05020d428d6c20f26a247ec35f9007233608f48d6520f84064f8a759c54f1d6501e60558198804f009c03c84371055429e2038e7ea13f08dc11d822123093fce10f8ff2a00b025442b4079804e01e421d844703a5123e203920e854f123c29e4079a51e009c2268027086a0a9c4998201200a083c9a8938f271208348fd86bf00da10d421c80791a1e31c406c909e80f3429c84f80d900f2329c64f90a980f63f82853d42718a9427e16c90a8849715c43c98769268d001e1258006a08701ec84942a7854e009c21a843928d6401482192911ed2080c06c82d9213d410e1538027086a51ac80280d31ed2080ca2a5005889e009a7f0c78502aa3f8248cc5f50381009e013923912324a3a6d4c07b0752403a48cc3b91231252e24d90269233009c17a904290db0c241c840279b52009c1dc894a804f009c43681d2812b21040c04027923221b468b8da9012a))))) (q (q (q (ReplayFast.packedGroup 6 0x430471183f0a8cb009c7b4946528d5492e0c79389041a01b40e080150bea492aa32c20327e60e8477d83f1243e51b400680150105516639e810ca8971c4441c543d804e4fce3f98d80994b36bca0e93f3194950e669e8e170862500a70fc619080e387c732540385e234f4a0e8e1727c632929fec0d919494e4600e800f019145be01f803d069d21b61fb826a8ed71c548b742b5a7fa512c06542b38a8612342b0409787ee09ba013c097281a009a0f6c6df0a85009e0ea83b903da48e401341bb80120502013d3910612025c01381ed037618b43b8841520da1f820ddc4370a3e10543e3830907e21e2c91181cd2806495415a82b30ef621b41c994ad0376056ca1c876b0ce21994363857728b21f1c9c5860309be1c12a1cc7ef29e9500e20a94688ed71054008876b275b0d4c0218350a5470684951539183da10dc04b8415004e4eb41f2830d27221f7479787db0bce17ac31481cd01e204ec36e930f0e3a530438253fd8026002406553ad812e1054013939120da1f6a9c8c771012d4cd600f8011018d4c4e31d8433036539c62198e709e57401c3f290090d6a1aec9a64ee190a223e248cd4f500720d3a424c8491e15097e1d894d682775194165409784be0ed40f6825f061210f448c818f1dc2025c0ea84130f162bd4578813b11523cac3e4925507e221b41c9825302b64eb43d24f2b9dc2025c6ec8e17084e07b412f8309123222a477080971bb20754209802719ea0fdc0c78af515e204ec166807b0762112c458884128724954a018e3926725372770c919031e009c04b8cf515ea2bc40f6825f087a0c2409d82cd08120ecc0e1878b115201eca4d8c3b1e561da4994835106a64e4434b93391c922bf639b8e4c9233074c04b8ca503da097c184802708120ecc28f81cd29f2382c9fe8309087a1e2c31d843315ea2bc421e83090ed24ca41a8869725ca1dfc3d08ee11c211bc60c7843d06fe0ae448c9254812f2bf4378825f288e53fca7e931303da0c241da88a9031e10f4013878b03aa1da4994950106a604dc0d0809695fb1bc40f6825f0276009c57e50ed831e1f2499a80d095fb0c2420483b3087a063c3c58f2b1152070ca23807b15fa4ca41a883530cd607d499c941324aa43b43f7886ca82739543e88e4c8de31bc40e95403861210f43c5820b0562496c3404f2baa0641b2378c1ed0276097c01381cd031a0ecc204843d06121bc43e4925528891bc6184843d081206343c583b329f201eca528afd20da4ca4a80835106a61a5c0d08f2b0fe61bc47014afd887a1fcc57c8afd0ed14fd615d9276a77f153c056810ea52319340788efd09be1c7c2de88758a7e49442ad848684bf097c0138301027502ee12980bb09c51016210844a84bf04ec22a8409059a4a440e184051b5e0ea403d8c3b004e526c67a81ed1dfa48e40a58e170f8a10b412f8875107e060243ac403106a21dca09819704da1dd49fa425f804e33d439e8737276a20bc418883510de504c121877504be21d2202c07b0276115494881c3059a10127afc833276910160f68efd2472052ca3581ed24721fcc0138cf7187a52649f384050dda213442883a910f62504980826d1ebe4fd2948c1ed027611542048027039a4a4467a8daf00f632941d481512472385ca17885910ae20cc42094bd024a502c9da854f0aaa1cf47008ded279e09cca01529180f607b491c946b03da04ec91c8455277e073428f80272522054437683a9279e1c1c315827309be500c0468fd51c7216d40b654038e0e0ea42ad94031b521cc43a1901529b64042a01c7070ab622ec041911700be01943a1853d29b644629e7d013287a446a9dfc1ed004e48e4a52523f8d2e1a4c1aa413b83da48e409d928e993f05540a88c9ea3870424852d1c3035d3c76420885682770ee409d436585ca33d209dc1ed004e53c40c6841329c20d94184843d0f163c745788af503a61da409d4f1da9e253841b281ed004e3c740e9813b247248fa09dd0a5061222a421e8413031a0d4c09d81370342025c3359328812f00940728253012d48fe85294fb0612104c21e818d0f161da2852c43d03c24efc0db886c9e3b53c4a7083651e3a07b401381d3061222a45438a8b082610f40c6878b0ed20d4c1a8813b026e03940128253214922a60b088a8a14b10f41f882c511ae082404194209e3b009c415c2ef05ca33421b2d4e103da4a3c38f81ed29c20d941f281d3251e500c41592a686cb538491f8dd91b5e10840138cf5074e3c2c4588841115e21dc1798f171e3a3c6c0e983f715ea2bc441594f1082606340f683f1048a094c40893cf20de502c092813b026e039401290a501ea3fec0bd806306ca45d291fc82b29c207b4a8281d32a0e1c7c1f2923f03d9541ea70928eaa0b20aca7094f103da009c4008d8d19a20bb437684132a0e41b4a82550799a20bb43768413031a1e2ca81950587524662a81c6990e0552fe0a594beaa0304ec0fa8354a983530497254ff950e1fdc57c54fd951653ee3fb8afc9057538441581eca9f3104c8b8813d254553de9a9836aa9eb0d3ca6e81faa9e71a7438154f1a9c20752a77c7850fcd1da618487730ed23db23c5c7cd0f151c5e38b871d0d0153b61f4856aa9d719bc38154e98cca4a9aa73c16102b60092a72c0f11dfa50dc03682c4a9c307b4a6fc40928d143b621b84092446) (ReplayFast.packedGroup 6 0x7341578c3b288e01ec06b4115806e50c206bc0271afe0ebc0968d3d1c2e1c440c383ff05e2387c73f93dd09c2065c7008e0b0c0a17542eb8099014a026c69e8e170e22009c6bf83af15ea2bcc5788aef05f60aac70880d7022a06dc0b08fb12672422208ac0db01da3da497f80df0a560e5c3308eed0f3e50fa06bc4310f8a0ebc06980d701b6052c0b0817b107a20fc4a1888b0fce1dfc3c187811ed224f41c983030652228408a81eb0492204a7b4d0d72672405270fc431108e212c4a1887f108205ec0a58e1f04024fb41514e1f872e4cf43bf8e110c6e1f9a157c07f055e0f46a2394a8855f01fca238027055e0f449f9474f80f604b498043d18c321d3a157c3af28790aae0c78f6885470abc1e382aa841f0bc4013820f1afe30ec03d83af1c3d083e0e682f100fe009c151820f20de0f441d7935287a310d422b83f31e2e213443d83d12317511ca52506f804e1fcca238d809ed353b4a1a420f99621bb410748b79afe0ebc1b2441d9ff6426c8a043d183d25012151c07f086a48d203fc07f004e0a8c1e881d1083a4c7c94747798ef222da5e1c13527190f4603f80270816114c1e8807f08a6102c0138bc317e6300c5ec83a105ca4caa5e1c07f08162f0c66382e519492f0e03f83d307ae0a8c20584531786009c1d082f100f6387e7fd812d1c3e431a78bc61909c12f0e0138cbb05ca02a4925906f25c64ee48a08009006a50dc7fd82350436465c8ba86bf24c51de69e1844a8547075403f80270816114c15183d19afe36bc1d08364854701fc205877908a6009c1518bf317ca300c5ec842904060e8412393d322ea3c5c1e8821517850a8e03f83d308161de4925818708a60fcc0e6918b0546343c66393e727950a8e3bc8f690852080c9e99175235a085415183d0a3171de40138d471a0a462c101945122e94f761ff8613026a066a1b2cd7f06ca33d4a4d938383d241bc9719140a6a72f64995c1e90dda45049bb91989f1310ac7c452b9849a539203fc07f03a94a861268efb8886539203fc07f004e10dc22b82f51df635fc90dcc3b1b5e33d4a4d830507420ffc0f4812d1dee065a77dc07f086e115c17a82cd194a0d7491c8efaa33b02a4a478f709df752940f494a9294a51a474cc0a91ee21f44a47435d804e0d72652c0271a8e300c66393cb0dda07a4a48435d8fe648e46c0407f80fe0752107c0271d3234120b8c04702e101fe03f8c3b1b5e009c6bf83a11a7a0b64107844f07fe061c214941d06ba063c03d812d289a385c3e2871110720914a278efb218246241f8811925fe0c521aecdaf1a7a10a416c8ca52805083ea0e8d3d08ae4f4c21c93fc80ff009c107877900fe351c6638d0f2796300c20093e680ff083c03f82fb06b9462e7b482030ef2009c5f98cbb1b0252c47b84f69804e34146588be527ba0c1420081e9025a3bde425888d06510d763bc8457083e10ec21c835d2832467478b87d11d32080c1e893d322ea0a8c8d64e99996207a4a49420f804e083c6a38c030c3243b43a7c07b025a4aec27042879d324ce2107c07f004e492c143874f29a2113c0e6818f041e51447b487d11ded3da65f2807b025a4c049cd81551a6d083e7b487d1041e3bde1018efb28da461c1408279226e0fc419390c1006e4ae270fd339006e005409f482b82ae18e41b7935303651d3e0138d0505b2080c3a7844f1056063c3e887f31b021f24a28864d28da461c94c8e9904f2020c1f88883801a0c52415c0271a0a080c21482d918c20364a1e87c928a21f4477c932b230e0c0c950474f9a0a115c9e9843901b23182143c07f2496009ca3182032316083e9c7820f0d7e1f0203fc74f0eba01fc6638daf1c3e300a03fc0270e9e4bb4a2c875d00fe07444158883050e35fc67a8dd9060a07a41fe84210896486c1954287804e220c3ae946528d63bdc1438401060a4e0ca71546ba28207a44008cd080ff1d7421b8457059a519418283a128d633d4a4d81e907fa0cac447883310f609b439e8737000601fc8a984d11bd951ae3ae923928d552264468856a8d752a4a34d46508020e8418294a5270707a49c18f70a8cb009c6bf8bf31976387e05486ed1c3d51660ea874f05f653429f3c1e929110f4620087c3060a21cc1e888391132480c99887e527cd4e0e9c1884aa833009c6bf8bf31a0a318465d8d81293a5062925c02721db0ea41d78d4686bb009c1d08bf31a0a318465d8d81030e100c06c824706b91d3e3a781d49def110c876864d01a2487c08e82bd03810a1e1438c3c9107220c6a383ab1b19220e1d083a51aa91d3ea11875d299e115c16681cd0e9e091413c924b28a20344386888300f65132441c0271106351c601807b0802186409683af09c24c044268851029620cc4a08e470fa6034ca2c48838f86009ca31842904060aa44408883127621bca32840107423bdc41c546597e6186420383a900f61f4c39b8240a8c734145f2840107420c1430c812d09c2512e913832ca497009c9258d7f1a7a30ec6d78e1707fe52ac0c387c52895492e0138f69295651aca3187c304064fcc20083a11dee461c39288388e9f063c1668027249651943e480d11d26488c1f886c10e9e487c08e8023001a005472390ef0106034c38986810d321a4c14a809900f6525ca0e946717ca51b46015465804e51946bf8c3b1b5e50741d0812d1df6)) (q (ReplayFast.packedGroup 6 0x824030933d21e6054c708420f841e09b443c887d10de207412187432769083e39b873d0486083c9da42a7881a0bc401382fb03860d9444194391e5e45b426e875d25da1ba41538cb1198e483c62542a798e2220c3e283fd03d23b5c9be82471a6104ce09982f1004e1fcc17b831b19762fcc6bf8437081e100c05487c709ba21c46b980a11e06211c4268895106621ec40d826f04da09141e383cd07e20a9c6a383671ad64efc2a7823504361d2c3f2823106d90d9e0138bf31976103c26e8d73015218a43ee921f1c46006c0068015018e020c03d812f1f3d0a9e21b80270fe635fc3e3840f197621c40508bf3080602a426e8d731e06213443d826f048a0fc41368833149a293c18883670462043c08493bf0a8a15540698d6b1ac209a402b8717054d0d9e1db80270fe635fc65d840f10e22fcc20180a909ba35cc781884d10f609bc122826d1096210440d883301421f1c5268a4f06ce052c83280cd1ad64efc2a7823504361d2c83587e5070e41fa1b3c07b025e05ea17bc1330fe60d9c90d81d505e21f1421b840f09ba0bdc5ec8cc719d6061c1ff8305074210b409a93dd2496211c426884b0eba2284419881b111a1f6c3ee824506521ba42f385eb0c524b6467190150a9e034c087823502761c343a542f7881e137421b87c705e2009c0f483fd157622dc6018c2f01420c141d08da505ee09a431481f90fba1d74195888f10f609ac12283f1243e388c006801500f6020c0988fba9b4b103c26e8c2f116e04c49b34abb87fa07a420784dd086e0bc401380a915761ba4136887910fa2234901819d1b4a181418283a10fba1d74195436786ce41cc0ea5065881e0edc844805704160e5a55dc40f0f8e45649c587db019a17bc976876d0ece488c83287250dde419c55d8716a0e7103c26e83b720e62f6403d8ceb07fe04b41d792bb28e141d6105933ca0e7009c0f483af028641cc45b8c2f026242d49bb90d4a0e702a409690b525c641321b3c7f31bb20edc03f413385f60bc401387f302660c6c6828cbb17e635fc2078d8d0e2210c443883671a8d04ce09981cc9b1b103c1b2c435265504ce17882fb0fe604cc3e28365110641cc6088cd11a2e36340c383ff0e22091c41c5073804e10e4207845709ba43b40a1907326ee41d43ee862925b20334825905b064e41da83ac75d0f7651a40f490b3229204b43958be507fa41d2a34cbd9198e33ac182924aa0eb07a41238ed7216620e40968c02a0e745643ed92d9019a1eec83a873720e50d9621f81d5081e4caa099c7c5004e30ec67a8dd91a7a061c1ff82470e2210c4099883906ca0edc6d75465881e1372a31c285035551661fa832c86f30de477e4129888604a2a29c1652679058e0b28efc80e7058c2498072a5571b1c955544f8a92043a4a3c13126d122064a388810fce1dfc0f5543390ae22647ad53f9848e0ff44084f5b860a0e8ca1942b38c860acc7ad4d319a1e32c469893f907fa04c41d1885511160cb2a26c3a3065931c61e6830518e23c9c687544b8f3a12442df916b287f172c2b0543d817e06aa18fc87710220c7c1355419a44a1b748ff5407848e3c9a729c4191ca550161cf9160a807488c20c8af0a7972bd49e593fd88320fc23bcc39f0ef10ac61588daea7db1a74380524b87fe492c9ee53e5888e1f240c7922327ca48ca9f3c3a306dd4f9637a9406a7a720d42704873825a0ffc0c38ef70652176c4395227a44e138277bc3ff025a3bdc2704bc387fe4f749138bc28eb31d642b983149fd3179c7f445758aea1d6a4a4c42d271a1e140aa89489bf737ec0558c34a7a32fcc0558d6aa79719f40118314a787006c00680c8a773006c0644ec185c23b02793c2e11e4d37d61ff93dd1be94e3631b94eea70704c4617537b88323a3a9b5c52b01b54d4ea7f8af0a6570edc22b44dd8c4a13720f5c3cd060607aa931c82d021d492e09a944aa46b00d406451ff8cca1c828c5c6af04d318a413441338152061c09950898f3e015a837c6e9271540560138cbb17b20ffc96c8ce31cfe153c8ff4fb1881e1f72134c6f90eda1f6202bc62922b21f7437986f900ad04ce09982689e4f10bc9bd4f238d7a1a02449c76f0fb109a60548403030e4ea40cb85db04d10c6e6aa87fb1b0109a6190831b112609a2099c3fd02653a6621184311bb5387e9b593cd1e452bbe182884f1e4521ce4468872916f1ba43779159184d220ea558d0f085a34fa1b3c2470152100c0c3826f06ce21f42ea9203275121c637486ef22b235aa41ec8ad1e151e0e2158895240e0dac0d78201083b034c16243d188824f921aed45310950c663ab888285830af417e42b190023632049c2c10125096e12d88a08267211c42688a110f604ca0f5c39304020aa2099c3cd063209a2094c8951142091477e80f102960b14100836a81af04a4099881680ff009c15881eb059a01fc6bf8c3b00f633d4a4d83ff075e04b40f48197109a20cc438887b276a090c39c826c80ff035c0f582cd0562073403f835d075e0f4478b884d109621ec446918b080207a40548e991e4d07ae1588027116e0ac40e6807f004e41bc0f5807b17b20ebc17281e9083907ae03f81cd056241bc01383af288e07aa158c0d700fe10d420593d0855f00fc155c69703f90926158808a841f21bc41841eb85e252949f980a92705035e03f8435041e) (q (ReplayFast.packedGroup 6 0x4248e1882d1062052c0a9815110fe21bc7098db1076e4cf410082410e560a8a04ec02700c2360467b820f004e01846c083af00f633dc0f4874f081a0c6c65382f115ee2bec04c80ad014e0274701862b035649fc40683b7267e36c47f28151006e22ec878480d9fce023401b88bb0106230424b90f30096019489b814d229e2034990474f8636073208ac2f103d2045218dc06105e20c6c3a7881d082e2a2c3e3937b1e5e380c3ae854f111e1374706488f8c1e009c6c08ddb07560fd40c7807b02622aec69f824d08860fc4181832d111e224441988ab108a04349b4817b01a652fc7094abb804e3604098860f1bb60fd474c844b115e22cc44588e5106651649b4810d060a384c0698ee31b612a2e3a7928e903b07543a7c1c30636018417880271b0230f41ff874f26f6380c2a7881c8e9f018403f839d187a385c0138d81076e36c43a7830502aa2f0c7098a878b8a383218dc06105e2009c6c08cf703d20c6c5438ddb06020eac947841b1e5e022c3de9140950f070c18dc02700c2360467b9499041f07a4178807b075e083a08ac6ed23390186013811505e2018418d93f3081635fc3e3937b1ad6153c43c8c61039a06343168f2f22da1ba45438d05049a10dc17a83f11b1a1eec90f8d47017e01ec00a811d02a2020c7e94a878c7610cc1788711241203649f188591d72206c114874a90f3009c9bd8d6b081613746b9860f03862fcc9e8807b025e043c8fe81988f4f190ca2543798156520473f41158ff601843d3928f26f6106426e8dc51b9a153c43c8f2f22da1bd408a841909ba37345438a8b00f60ebc09881d3049a3cbc316841905e2009c1bc87bb0132043c41888411a5205ea3ddc1ab22ca0a321bcc24d0f8e10640c6844307e23cbc3b6916d0dea18b4729868109ba0a140d58e2302323d8c0a28009006e0de43dd4883843a40c23ddd0190fca1c747b441159b8a153c68b87111a2e3a6417f82f1004e01ec1d781310f76045455d8c7e822b10fc08a47bb9a2e0eec8d68e5a822b18b420c88830f7604547df81ab017e50c208ad165022a401ca2d934c91073fec8cd90c7232a00dc45d936a90f301849bd8dc50a9e0bc460883ff103b39fc055884d10664eca3ebc42d27191e9e43c818d00c2102c3f980270fae0d943d387c70c5a3cbc8b68e530eda1bd440e824d086e115ca0193cb07e21a04711921f03560054144865f0e2e0bc403d8f2a903b01ec17880611e5e102c7478365004e43b43de8ffb011a47ec8ba94430a9e134c8ca47a780c2102c3eb836510f2070c3f993d51b5e0bc41d0807b285e0e1c42c8125026220cc9568e0b1c02189c2a787a68faf018417a8879031a102c3f98027103a1f1c747862d1e5e45b426e8e530eda1bd4142828108aa113c3eb81ab2806046409281451c46004400480371ec61a0403d83af11052aee31d80d91d71220e80c8fe70fca3da4a2d86b928f5207603082f5059a21e43f98d3d00f60ebc21887f300c2102c0e193d50c76482406c88571d7221042a7881d1c0121e603088791106102c74784dd1b1a0bc4013814310fa43b486381cd089a4ae41788abb00f63efa55dc2f1011a47ec85f94430a9e432426a9431219600e410e90b2910701844418878943310c490448838816137417a8e8f004e050c43e83af1106115445bc8b700f63f024a4d0d726a2430245bd1fb28824304826944301562f941018c029107102c1d783b709ba3a3c03d887d004e050c7e0808d1106309c2a784d321a1220e43e92bb1be921f6096938290f3018420587f318760d9c1b287f31b5e0e84178840b00f604b41c393d508724ae409687f31b5e10b41d0830507fe061c3e28d3d283a1c4441c8949048a384432393c5108e21ac0cb9327047d21c61d0807b02620e1a40ed2ad024a060a1b3c45500fd01863fd80608267156c046408ba5da4ddc3ed40618266009c030831b27e635fc0458d4721da01ec0e18c61285e0544802408b804e103479787670eda45b431687c719762934527818d05e210d41db836503860bec630808b00f610cc31d83e506ce026405681ab1ad60494832814b03660db6a39885686cf0d9421a802719762934527871706ce06cc8e1885901a620cc16593bf0416015c6b54367876e2934527814b02a641941b38d7880c304cc178802700c20c04668928f03d2106c79784dd25da373403d81311fca42cc153d339006e00540a240618fe60bc4013840d054e10dc030836d19ea331c03d90ed09ba33ac09883870386312a1c3c42d0c760544195436d881a063401383fd06da1f1c3168f2f22da1d7437481e921da0e1c04c81ab024a388c19983f1111e091443d826a870f009c87681e900f6083a1b6c3fd081a1fcc0138daf00f607a48768305041e502c09283290386222401693d480c31fcc153840d076e0d940e180611432285c67a8c4b00f63cbc8b684dd086618ec1d7876d0ece33ac098832b0296054c8328cef06cf1c1499e86df05721c5c159432ba9aa06ca030c40d076e070c1b287f3054e10dc0c682f1004e07a403087c70c5a3cbc8b684dd0eba4bb43b687670dd2022c181830f065602640d58145006e01ec1d78fe6865707a41fe826d10f222341d7832a8117488c3c583f124aa3db404592df0032008c17bc7a102d501860f482f1004e4f5403d83af041e502c93f8fe72672) (ReplayFast.packedGroup 6 0x4dec5cd812516622d544c2898109ba0e047298ba30d02183c0a2800b001203cc1bd885510b2222c4728885065a0cbc9b483c117520aa4321944b0436052c195437b9d4606cc5d4814b0f4d08fe081840d075e0d9403f82fb168a07a420687f3175e3cbc8b6808b0d3211544c289810ece1c5c8aa823f0fca1eb48ab425f8742097a150c5ef20de0282081c1030399097e182812d0542097c10d838685430c141ff812d285e5224194425f886605ee0a8825e820701fc5b383af0872192c03f8b1916ce2ec40bd810305420edc5bb94e5085a0c14122824d10e607a45a242a180fe2ec45b3810308722c645aa82db076e2ddc182820308a21fcc5d793c50f6905ee03f8b1916ce2ec40bd8b77060a0a8417a8453168a07a43f98ef7175e181430987dd0ede2e8a150c07f16ce2ddc21682cd0872063c58c83ff030e1f1417d8b5508161c4441c8203048a04b422a87f312922ebc0a187c70c4a0fc471187dc82f701fc58c8b67176204b40bd82f508aa114c5a281e90fe62ebc04582a1216905ee03f82cd17620bec3f98baf00fe2c649bd8b9b0c2e2ec45aa871108162d9c096843907fe26144c083b7070213740a1819b02f6435c42583cd25fe223477b832d03ce1d743ed86f501621a0435c837a900f4e6c08a8ba88f6b211c44483ff025a138419686050eba1f721b3d20725350a8626e814284bf53dca174241a40e225445081af05420daa081c43908ae103c081417b830e10c43e284dd174651c4423883511420c0c44094350c6e2ea2081c7f3175d01fe12f81d300c3009c03087c9087601fc0c6840d2446097c91c864905e24a5c3f687130efe0d9ca28810308ae0e749cd87b506b21e0c120910d21f61abc39b910f0d3a0874878410388aa040a090d37f07e1040e1b3806100fe43b4206843b24720beca2886490fda4a5c12f87c927360d643c1877f100e43f408192952121040e0c6841d0a5604840bd911720aa0fc439e810304f24f3a403cd0518aa343c0a78d368f07327c9b24779885650ca394c69124490ac621d9212823b04741f84277882e18b4a31916c84bf018403f87570e52070c223802705e2511c9cd825f07760ac413b8155220e0a5c03d8ffa8eaf111c0c687c908363eba394c061088e19340688e9300fe06343e4872905fe0c0412682bd082e0fc40e0802702391d3e223944707134e6c0b741218a62048213bcdd310023842090c18d035209dc301812102f504761c4811c8e8710843bc4729838601fa18cd0ef03fa1a743ed407f80fe0752053d3eb063207f203fc07f014e102c030843b08ae48440e6441d803600540794383885e0364759437ba182434c10e90b486370794010801702d60e6a03fc1d508aa029c20580610876009c3e4807f06ce0e0418d828104ea07f49c587db001a17bc3b3831507e10c6e030843b2426029c2058061087601fc1c082f506360d9ca2880270f921dfc3c8837b1d02488c1c1841d1d0d0e0e030939b004e0904743437b80c21e44053840b00fe0e04013831b06ce0bd49bd838306f6107652783a114e50e0e03087910efe029c205843b00fe0e049bd939b004e09041bd43818df61db43ed437b881610ec3e4837b1d0e078c9118729052909064f98a4f146e29cc570842f04810dee9c89235003e3a1a1b3c3d100c10c6e22a8061288e029c17a840b059a009c03f937b09ba43b40a1831b10fa22da18dd37b004e21e42a78d6a814f029c0ea4243831e1f24911908284830c1441540a7814e073211fd1530e56455208ec11d02f5029e053840f00c210ec749823f0f6e115a11fc06124720bea0bdc7570629053e1828115885620aa053d4c9014e37646088cd1004e04546aa40a780c20734068871f014d039e7af884c814f009c03f839d08a201840e680d11d261dfc1b382f10a3e10ec1c080a70f6a053c6a38cbb1afe3414376807b01cd053e178921b0f863294182814f0852080c9988ef1112e20d49fc8f1717b1053e5f281151961039e1019093240245ec04687070e863dea053c7c906f60e0c0734061863601840e9409d882e4ab2030c06106361d3c04e80a726f6380c2a7916d0dd23cbc31687c70f9e10340c68ca705e2009c6c0807b075e053c12682f5086e0fc43dd83030132043c416817b265636c20bdc1510f05053e03d854f0892329c1788af715f634fca4e80d91d7204342ef85d5105a20bc90388d9035e13d427d814f029a00bc04f8809129a201a053c02700c236041d7807b1c2e02743a7840d0636329c178824103ce029c69f824d05ea10dc1b28db1060a05443c1882d10d6090c11f87430402107408640a7804e36041d7807b081a329ca4e80d9014e203404c8365076e0a040bd92ad0356380c31386eb26e638320bdcd81075e04948b2804302f607f40a986972946384a120c0271b020ebc03d840d194e0bc4120824d05ea10dc1b2828d1b620264062830502a2380c3c1854f24c509066538d3f293a029c04c880d076e0902406c0271b020ebc6d894d3060a054410194f6848334fc06c807b004e360470b8401081a0bc421a82411c06153c0868eb9105e18e449d8e13284a1d7c54342419b020ebc70b92ad024a05ec0a581531c261e8499e839507ca0c4414a85c50b961bf47068def011a2a6c3be875f0da240f20bdc17b1e3a06ba053c0d9004e36041d7807b05e2)))) (q (q (ReplayFast.packedGroup 6 0x125c02592f31c89012e350869d0d0a11641f183e90a4e0154025806f00e201947148e311c9a395471086ad0a4a394436c82a501ae39643db81f587221b1a06bc1d90e9a0da4331883b040d015633285270d421a74342845908d217fc1ed85ed0bf61254292892d0072010c01f81f51c9a39547108e511c4a166c0d58e1d0a3a36942db86a90db215ec279808f1c5239646118d67155601543a680d70cc524b6292869d011239343918e509227219c0408e49092e4bca433c1df0d2e3c8a432c7b707da0f8c1f4839b1c9e3bf48fb923c80a31edc7c987bd1f221d34346845908d201bc87a85b9125a482c35385271e123e3c74881d900a20a9482a835b040e2194433891325de1b647c5899b1cee03d477250558bda17ec934859b21313eb61128f088d8f1f2c3e486c71f593ebe7d78f469a1f1f343e584631a1d406601784b2871f16ec1c74d3da3d6164c69e438f8f961f24364838f0f55141e3e687c70e8e1cec72285071c991b9e02383ed07b61b9c5018292954b2a943f98aa89e471f343e584631e45405601f827f259d400e69e91ea9fe713cc2374fb58f9a1f1c7da4fd38f9a1f1c3918e4d1f6b0a04a794faf82ee3b3a7d6c5b70f553e7625184a91eb13bfe7188f01093a3bfa7bdc7cd0f96077c23086a30d013da67b78f61093a39227adc6ef0dda2e72120c42507ea0c14225824111593cae097835d28e13c7e3e492c69e3b105430f93629e0710ec3f64ef182a24a6c1d1949e9d2f137c74b4ed787ce0f841c84eb384fe3cda74cc27f24e93a3e19390d09cb701fc5d74e1f9be23a2c6b24e179c2e1e843cd8dea9c2f36543cc8d9a9c2708647fa4e1183d20ebc8a04ceb881233ac22b4b8b8aa2155c5c5406180c22e6a0ddc015037538361ef84569c17066447b86529c071594329890511de499a700c40f0fb51e3630386310f1a4da26fac62103551e3e247878f0365329e270878f1d45327e3068607162a329c4a78953193e5194587823f0ffa2c723bbc4450fd5084e37982128df31be43bb87e09bb717240e64cf799ee12a425191a083f307dc0fc80090cca4c2a6ecc3b5288901e630b8078870310641c04dd384aa3ed2656c413195915d61ff93bc86270c4c2ba4dcd87d6028437483d905253716321939e9b63100c78f4daf80de4e126d2c5b91a4936061a89085069d35fe201819c9af30f4c1ca4d6ba002086c8bc4d619ac24604110900a9ac308dc7f94d559ffa45dc11291929a8f18cc31a8631194534fe2fa853a8c47164c3114d3d8b220d4a69bc6330c6a2cd2698c4251d4503fe06c93d881f703f407d80f701fe3e9a083c5f50bfe14fa082c107020a3e72692c06f0929345e0098009018d343e3658680912f041407f81071f39144e28988969a0b08d410d918c99ef469424e91a88d4b1dcc0f886a499eb400c7fe849b1ffd33be332849499d70f741e9835099c7006c00680ca99a3046c0a04cc7842e08b47fa4c6183be318265dc62d0fc10d069a683411e5a38d41148ef495372a6ca104cb18bea17fc29c4091a2de0242653c60b0c1a2c6a09cc00d061604e4a7a4ca5882645c264fc60d0c122c4a63fc18f1f5931c68f5827f0a312a6ea2f823704763d1a43cca9b10f131860f1828e98ab18243038d2498971a743844c3d8dd2028261dc6090c0e2e5a617c6bd0bd5309e465847b101e1a7c1aa4c11a00208948bc4c038d261a5c1a84be58d2a120257bc60b0c0e373a570c60d0c12181c6114abb9f4e40cc279901c8bd7179c2f54a9ba13e2a6c11182391fe12a6e84f8ff7043e4042545c14129e92a1e18583e9061a51e2539c41327e20d4c1a881df278d293e3158514946f1a748c849f38c1618343048c28929b182c3048b9c9293002c00480f28b1b163498848c18c1618343038c30916f4fbc8df489b8d3611ea44bc69b2485224e1ee83d306ad223e42981b2911300e42ca4341868247ca440c881111e222410e8235292d223e440823d044e525a444cfe7045244da440c8811112086411894969113461410d90109103454c89e82251fd521e643c917522f608f47f7487990f2400c1138ffa90f308a4112919690e71254338857690df02ac5e7486b8c16182464948398826063491192f107e120ae10191828bd717ac29c481d892a14e2406c4292661202633b8256900f182c30486071bed1ed603e85530959168631885a08f4f004c8fa43a18bd21d6a1c3d3dd06f71e3c7c44241885e06241204243888e090a195c62511250aa605786ef291e3ce211fce630c9208fc379928a847f015c8c583d30fd905ee05786ef1c3d040e08192390c9205ea100c455216905ee03f8b5505b62d9c21d87ed0efe4a5c38687c926ea2ddc1d083050852080c998889b110a0aa41518245048e034c5a2840b023a2cc41828806823b063c08e81c0820701fc5b3807f1762040c03f823f065610344c0898516ee0e84182837b05ea10dc0bd8201127e1fcc5d7862d0702394c38b437b96ee0c141d08b55040605ee21681c302f62cc2197cf2f26c245b2195c07f168a07a41fe807f0206070c598823f16ee0c141d0842d285e215442b888b11320ca47ad81310f0a2e8c2e28ba8847f040c206836500fe08fc17a8b550e2210c41668103086a0ebc206818d03862cc431d87f3175e1f1c3168f2f22da09dc3ae82790dea0fc4181830f00fe) (ReplayFast.packedGroup 6 0x3e0a02cc74100aa3e043b08f7d00b239cc13f808f8e763ca202cc74100aa3e0412c87090ec23df43428485000a0fb42ff83db0bea0f8c04c802f09e6016414988bd0cb620947828229044e39147a1803920c63a3404780b7032a22ec0e092f6911317fc2fa89131e521aa47c087231f06196c7828229044e2222491c23d1c89244e11d8239111339149438f428ec301542428cb10e82015434b84850f9a1f2c0ef86b90d0200443b0485f8fa22b5a3b0c7cd0f961ae442f85ff0bea1f24390853b01be0af47828f290442020c722474180aa130c24287cd0bfe1f2c2fa87c903be22243a086970d72217c34080110d0e1c8429d80df057a1cf47988f0d0442020c726474191121c2402a84c3118a248c7c587610e823cb23b0c8c51f161a2400289131e121d8480a89251ced248e44489231226015426188c5090a17fc2fa87391e1a08a472690630a75248e02a8889090a17fc2fa853b01be248c77a823b20c638c2491c2290446248a496c03f04fe4b3c29d4925a6460162491d0631c6923163e687c727d91c9e18b8e7c8e13015426187cd0f8e1c247b086970e4e1c047b247278e123d8402a8f5d090a1f342ff85f50f921c9c3a08f671e421ae439082bd0a752226242805519611d8624285ff1a7d1c2602a8f5d09861d1c79086a90e723d92354c7cd0f8e1a7414087088cb7037c29d438f8d7232c202dd2bd196101660178ff280ab0e3c269805900b6015454d8fb50e6e20ea1c7c08d00b2196c02d8055071e00143e38e3915363ed47a587d100f62e4a1c7c23d0472023439b88be80b3016c02c80551e8e3e4c85d8e490d520e3c7d64745a45a194a354d0bb1f5e392232dc05900aa196c7c887af1f25196e02d865b00b6016435487af1ea91aa611e82270d5242ec71846a98e4a1ebc72c465b9ea208f41138e550e4a3c5202dc05900aa1edc7c987370e8a01347da8f3a80b31aa402a80591ec23e3c02d8f8b0cb63cb44898f090ec2134c72488890fa23e443de82251e8d22262698e490f8e1f24444807b176522263fc85d11cb51d867c580050f8e1f243b08df10ff219646f64761800a17fc2f687c90fe61bb43758cdd1bc609fc28e465b80aa3d8402d873f1f15016e00287cd0f8e266c34e8fb50e0253cc73b8f2d09d20964017865b08de22f402d88251e12044c06f8e908cb700143468f9122ca1ef475a8f470cb63b3c444876080b73ed4796800511724aa402d82211d9e222472440598d52016439b8f951f6a1d1479a40598e8a14ac02c82290e6e42ec45f4059800a1f343e389231e423a1402c922f118a48c439b8f3113361a743808e6909d24062491cfb512261cdc78649138f9a1f2415d945a917f39347da8e34911300e426992a48d531cac35448238086208a41dcf4b047a3932392c03909a64bea354c0550d523ed43928f8a8ec305e472446a98e663cb202ac4d100aa00143e387c900f62e4c3f98b94866f01ec5ca42b784423c4202ac2b70d2e01543438fb50ab638d434b800507da0f8c3e387c911d642e47288e31058e0a7469187f31a41015615b80551c990ade34b84850bfe17d426a88eb1112150a02ace3d0d121ee402a87b31cb1015672a8e3d0d2e00143a680551c4a010c15583170f92504c2688e1f11d61f9472840559caa231c2bd88bf124a504c3b04005892e0cdc02a8697056e23ac0028e510d0e1c9472646878f9a1f1c3804005892e0adc465800500aa1a5c47587cd0f8e12747b387010e4a3d92331c663094212747ae46639c8a126471e4005892e015434b84c7066e125c15b88cb000a01547208eff0f7e198a28ac5ff0bda1a1a15bc055092e17fc2f682b723d61454343cfb51d32147228ac055092e0cdc00282b723d61efc85c8eff0a2a3904331c2251e7d14563318e35043e38e2261c5ff0bda145215bc5ff0bda130c15b85158a2e266c28a42b7856e015402182ab07d246bc8b292d30d2e07ec1ed86590d0e09fca6881d48d0f130c32c82b700aa010c15583e9235e459496985ff07b60f8c2f6851d0ace115c0ea4663893a088479044c3856e4c2402a42b780aa17b42fd82b702e248da15bc3db07d21dd42614055856e0cdc002849707b60fa47b48e491ede3cdc0b888cb23d612840a48f7d00aa16442c9915b06a50ade00283370d0e125c46582b70cb2198a343cf9d1c82126c71e4663800a0cdc15b849707b60fa43438e410936198c71e4687800a0cdc15b849707b60fa425484a31eb2198e79b817123d601540a485910b26075422a8352856f4ad472284a31ed507de01488ca80ab1b9c79b4005892e0014979805480970fb41ed81f703fa1a7414940058096219c24b86d11ec2232c8f5829b1c9600a47c580050d0e16447c8429b90ce077c35182079a1e02d678482211e5900a62ff85ed1c963acc28d40058da2219c0258f610d46125c15b8e7700523dec3618f8f05363e2c36c8f3703be343c78481d90bea118c2f687cd0bfe0fbc9558f9323d615e446584e90d4e05c418b82590b223e443a6876500fa247c491880b104a001405a4055809638f47bd86c31ca2219c72480550e5a391202ac04b1c7a125c7bd86c31ca23cdc35188671c920fb41ed829b056e3f4c149404b83be1f2c3e6846300961a043618d0f122612a424b92f31c6239447e9805481af38c402ac2231c69012e48984a50952)) (q (ReplayFast.packedGroup 6 0x15fa02dcd611aa901662bd847280ab1b7437082c880a319943378704809b33dc67a404b845e011c1199194808f46f411591aa80731b748ff87008053187c7d84005807205c41ed83e9000a00a42628d3c8053011c02880291ef9011e002803902e20f6c1f484cb2612400a014c051008e00a47c24047800a01447a1803925f2248a014c6cf000a00e40b886a307b60fa43ae83530b26199c9578029153500160288039000a015402587cd08c21f2c35192bd0e563e0a002c0550072012c3e684610f961a8c95e80471406001439b8f94800b00e40238a0300aa3dec02586c9000a1cdc0264005800a00e40b883470f9a11843e586a300964af47bd86c9008e280c262872500b21f243f2833680b31f1c3e48e591ca2504c3f28df080ab00e47bd804b0d7e014479b80550dce3df2025c05100723cdc02586e700b21efc7be405980a200e479b804b0dce0162025c0391c961efc02a805b098a012c0468afc809700e43df80551c96012c3df873700a9016e01c80511e0a07dc26682291c89015601c817107de0f8c79b833500a2456c7be40518072011c2ff85f50a8a014426685fd01110146028803900b6023c02a80b510ce0a6c7258f8a816b00e47bd8f731ede392c35f8f2504423c0202ac08f0072016c02880551ee6392c1a240558a8a00e402a84b503ed01560ef80390d46343c3678055011f00e402d80510d46077c7268e411c96219c0ec405b80b600e42a280b703ed016e24285450f9a00e423087cb0d46016c01c8f7b0d46023c71a85070e6a392435c8e50811f035c3a38735016a00e40478f7a81af00e47bd817101ae037c79640d78d721cc479a408f8d72035a02ac0df02e101462a280391ef61a8c2ff85f503be0144047811300aa392471a81d90a721b1407a41d99c6a392468780f480ab151402a8039008e17fc2fa88fb0a75044e01c854502263dea047c54500723dec047811390ce0e3a047c0390a8a07dc02884cd011d02d615b8f3480a3151401c8051016a02de01485cf0ccd02d601c8f7b016e1b1402884cb02e2037c01c8f7b016e1b1402884cb0169037e03a83ed07de0f8c54d823b068102de01c8051096a02da028c03923d6173402840b78a8a32c2028c03907b647ac2c8817107d217fc37485451196188c1a98f370292531a01cc0390e7a0142025c2291e1900e60258867007201442a284c303be02dc7c5869d0d52081a06bc2211e1102de025803900a2151426180b704521aa47868071127a1cb47ca40b7816e012c433803903be3cb479882290d3a343c77a40b78096219c01c80510a8a130c11d88c51f15012e0258051016e1cf47b940b780a2151426188c48073012c05b8867007102de02580b70073390401c808300a215142ff85f5141902de02885450986077c05b80df00aa393434e86a91a1e035a07ac2231c61037e05b846300a2151426180050f9a0fb43e583e303be3e2c7b08e4913361a743548e771a1e1a0479684ef1e121b0c7c782c7053a130468d40b780a20154047c7391c91015601c8ee680a3012c02a811300a2023c05b8f6e811f1a5c4338e4109aa23ac06f8f7480a3044c02a808f009600143e687cb0bda1f1c2fd81df00a23d647b784590d121a5c07a91af0f7a3ab42cd8f77118e15ec45c81d910be1a020ecc6a70d721aec35f8f751ef23c0436c874d03b2202a07ac04b04721b4c0258f3f011e077c3e587cd0d2e1a040258f59046e08947928f010a2a41847c68e891cde13cc07a8974847349ec79f86bf044a3c02028c11300aa219c0288f47044a3c24365823880a3015443381131ec2219c00284bb0f6e01447c98ecf10ca4d04784836900f62dba11cd0f51f5d044e02a8737011d037e01c870d0bfe17d42ca8542811f012c0478f591ee63ed479282391ede037c3978f7481bf12f47208a3704b2266c737802f04723dbc7da8f25000a231427484b3117a20940898e8901be088c78044bd84723dbc7da834584763c9211ccfb51e4a1a7434382391c820884780855b217108e679284d511d61ccc7ba408f83be219c0478f8b0d3a3ed46878f2d1e12088405bc0b71c91023e0478fb5016e39341ed83e9107608a47868e4f26821bc48fb408f87da0f8c04782391dea08a405b88be8473088c11d8e31016f12f4979408fa47a393a02ac04b03be130c7b588671efa01547c0869d0d52343c02ccf2904463c1202ac04b1ed6219c7be80b700aa3d0c0258f6b10ce08e47be405580963dac4338f7d00aa3c1403887231f0624f4047405580963dac02c8f8500aa3d741a281f310ce3df41148ee71c890d164338f7d0d5a0764342845908c600143e685ff0f960fbc2fa85ed03be4aac41186811f0e3ac4361874d118e48147c1405980963dac4338f7d03be1a8468787bd1e0a089c7a1405580963dac4338f7d0986016402a4239847208f41138f291c8a49ac78240598f9a1f1c62540558e6e3e02025c48500aa130c38487410ec23df44448f8500963e0402c8e73011e12142ff85f51259016602a84c30e121d043b08f7d090a22247c2804b00b23e042ff85f50e4e49fc1a28f43044e3c14391865b1f051c9e2798f850bda1f1c2fd8eb10b3615ec66f86ed1bed012e002899b0d3a1aa4794823b0472088c7228f431e0a00e4434882300963e1c3938eb080b301543a087611efa3e0402c80b78e46) (q (ReplayFast.packedGroup 6 0x1faa00cc50701ea118c23089390022007c06380f508c617ac2308507016612cc33c866b0e06118c00c84611e5e197c3dc84d8896712cc0ed84f30ff212ea259c5290a0e076c27986790cd6119423084b30e4618ac2068a4f0b8e1b62294c5070a52006432e452988ca118428b81dd0a310ade0ed82b68a0f19e4335870503b603d42318507056f13cc06b82b68a0f17ac9c544d383b64e2c15b44cd8f8e1f240ed82b68993127c255901a83b703d432c81da88e7000c6638d6a88cf08b410b822f1fed0dde89b914104423f9a1a3d175043a465a161c3b90ee233aa11cd1611a61081e204859083ef0364169908e83bb19e433582070e0906d631a865281eb06d427980d701e906d607a865908e6195c35040f5836a19cc33c872101ea118c232823903ee18f430e81dd0a761ba416182bd014248641a38749000a118c2308f251db63c845088ef4868f001478293db1e5107de27987f909e619cc33c872101ea1c9c11c8557036a19ac01180190022119423089ff03ee293c3968703143e1334176864302d62bb40a9910b03a60aec2b384552202000c10c9116847319e4339872101ea06d44c882390ff213ca11cc72712ae118c01180190022118431e861d03ba17442e486e912e202144bf816b02a6028490c86631d8d06d607a81b504720d1c00c80110ba202141bb8aa50aaa1b621bbc97112ea151c36c43478ce619ac26485d1154908e615b81b58cf219cc0da863d09e614dc2fb85e70e420a6c3e386790ce619ac00c8437081e4e2c382824d05ea0fc422b82c506ee4c2a0dac6730cf21c8407a846508c614ec3e382bd068e486430f84cd0e4e073207ac6590a5213cc39881b5092e03d42b0829d08c6118431492190b861aac73c8558836b13cc0da87f9155106d639884f30cf219cc29485450e42134c2ad84d1036a1afc21b82b7081e133439c839d039a4dac0a58cb908ce08e439a884b106a2104483817f0ca604bc31989ca88cf119423084670a661634283473589e61fe439a47398ce619e439084370cd6004422b82f5057607ec440473593222b1c4e58add025e01e2398c4f30f8e0a7235fc29b09e506d60da87c70d7d05ee201817a8e5f00141f683db05ea0a3a396c46508c218ac06285168e4f118c232864b01e214ea25dc0d715510b1e17a82c6896719e4335846508c24cd428b8519040f18a438141f788ca118415b862926f64cd428b40d78046006406b864d088e1a8430284b3288e4a5c781939b0e9e1dfc0e181f728ca18a49b5801f002203240118141097626f44d48207137218c470144bb897a12ec566897f156e04bca5a44bb8c62194c48288ef09760554535896914ca02ac1c744bba15e415c7a084bb015625ea0fbc0d7088e1a8430284b3288e193494b939b004600643a781c303821c9c00887ff131629e457381f7010618c43568a53077214ac6d447278ffe2712392c2f3021912f62a584bc8967035c326864f03aa1334259467d8c1a1ab2259c7ff0e4d0a7e204895a836b181413b818d2431035e392863509661924741843b26ea3c0c9cd877f01ae10bc0da896912fe4a6c0a89483240e175c14f40d78c923a0c781877f247210ec9cd937509661c9431a80d71466289490381530856241432985d7290506d625986350f92193c06c842f036a481c48281cd0cfa133435f86528e4b193c0e9864f039a4de439687bd1e5e1c92396c40d0876115c1e889dd12ae155c39682570e491cb64ab86730cd6006400882f50576020c0fd8881104236a206bc43b07a248e406b4727900a2a42239c64908c60064232801f08e51c963ff89f88e47155c2a889708e13152c5c546d988c6118436c93a509361bc6251901c8dcf1ecc74946d988c611848e281d923b91b2ea38812f25751b2620c92328d43063c350404b888e4e6a023c04b008d1afe305860915811aee0988ef08d5b194c47b85748d13214c329467d831a18ac90c4349885e329a1a2c1551e550cfe096817e84ef183430489b284af09dc00f867926f6095c17d833f068a36341a443459e5e106c0c687c706720d121a4c41b031a1f1c011867d062a0d1622683f0867f00640088f2f26f60bec041867304221ee443c4277a2da3cbc316841b0cf219cc335801900221c1413b833f03560a241b2924701061ee49a682f105b6257a19fd16d0cf219ac38282771e5e106c0d084dd004600440a2925706920d1213bc41b0046004413b844f067e1a22354d40d02891a863e4948c8d1313740a24687a7ba1a169a485808ccf02040c1465b9a62054ca4f462388aa3f922fec43b273517b622b83dd0eea0d4a2cdc41b035516461d9892e8997102426545158c524cb2283c6250b3513ce03f8984899b1f1c0c6862d2431132e18483b306a5131618483b3098710d41c844bd8aae25d225dc12f156112ce231801908ca007c2a2864908e748e495843ef888237621c7c12f1c150d1e00c8011259601da1a2ce0d05190d0617a9220866f01ec7cf4335906a22bc7cb42c7886e4aca14dc80505350ade14e901715e90a763fc87ff16050a6e3fc8a968477103c31487dc84732b443fc8adc840f155c4a941f78aae262a0eec61d276d076e31e8e3a83b312a44a54113816e429a07ac0190022021206fc1db03ba204206bca2513a63e249cd8a32816f02ac97e40b591ba13d2047c84b11ce) (ReplayFast.packedGroup 6 0x26d44a789c1117e1d7c4a244c38042003c09f8017010622f44da88bf098522f60078017010604b4261c1e103be0ebc1bb90c7042e43021cdc1e103ca130a082c105010a0e6c2e68ad28737041440085cd14fd0d7e3f98a92820b0214336800f004219fc2bc877d028a24bc49681cb06be0e6ca238105124a003c00b875f122624e44a7410594a204144e0898707fe01ec365439b810a24bc49681cb06be2004042892f125a072c1af8a51020a27044c38a7507fe51f42108835115e3d321afc579148226ac54688bd0c261d7c42588e726d22a0c1cd8a5b06be0c145e1439b83c2079421f81650f420e6a496c92f001e00842bc81450cda19fc042877d002e0714496893d151a25ac3af8938928b01ec7e6493d802e00841d6880113ea261c3fd8aff0e6a05a453a81511d3a24f491c8a38927b0b74120493980f6020c7e6492f826224b6520808510022942492c7f714a9244e0f090c503be42f49ee8835115e0ffc1d6924b078a085c22548bf825e04c44d040858cb217440078017010a22fc33a85c9092a17343368481004205140f081df1226290c463812f13423cbc3de89238f722202489c6590ba2003c00b80850cea172424a85cd0cda12040f081df0262231c4b689131f8a3f0c7dd8fbd14223f1a489c5d10b921734336800f0902005c33a8495010a196409888c700f625b2463c8c71226438c25390d89227127425090da918f3f147e184991f8d22fe2e680210b92003c0a285d1002e292454f891313d202144bb807d038a26d445f812d118e3e7a489cac9002e19d424a8021035a054c0b58a9f0cda003c2408017010a25dc03e8fd71fb2126432c8fda91ff01f40c148c7815202ac509937b155923162b1857e917f003c00e80c726f64e4245ec9ab27ba29fa1afc3a3074e290217bc1e1001e005c010818f031a22e409f82f702d222f41af89d5134205447618ebf1d360d840bc812f1da2389c524839919721ecc2e78ec51d923b3424f8a4286bf008400b818f05ee05a40f081df06be3be476e8ec31d4a0da41938f530f5e3d3a1afc1e103be22fc1908ebd06be3b4a45fcea106be3a6a45ec021002e063c17b8169001e063445c813f13b2269451f812d1d36054c6ed8a6c85ef0f840c781e1002e00840f282f69173003c01081e503be42841a8488f831a1f1c20d922287272814096899685ef0e4417b8392820b29441d68a8c82030c149f340fd873e053a07dc0fd01f604147d98101208d222605680ab17b921d67ad8b3f0dd62d1a434c2f1021d0b261648fdb222e05e485742c985923f1c0bb90d0859305d40b9900e858b0b2405882c490cf004c00480c890cb190c2468a9c84ab1f0c30888a284270954109485f8f2e1c6c3bb458d8b1a1fb2008c01b002a004242dc63501fd214e05494cd276120ee26f841b0c5a1bfc28480c5212a3c1c9144719a6d21c6475148399ebe242a409c7990ece1c4c409482589be21d2410c63f1e05204e32287e89017527c0d946858d0a066a3efc63f0c3e1fb42c6924e8d0f184c09a86868f4b054ca42471991ce215a389c7190e26159a3b5c36306be45fa3b4d11106c243ea3b0c00f002e020a3a4c07f13011d1e32492988e831f742f385ef0fda488c335473b8cde0ed418486710cca198a39cc4191ca60e0491986f50acd163636092330dba163239ac79b1e2511d636e86c30acd042608491fd0339030623a80c10a2d1cc61f487c707b600141a7877c8e5b18d444786528e4f010428984830d3e1f82008c01114e51c8e00888388e2f00449e3423f802208fa36cc01129cd015e00880568d7f00443b446af80221c5a356c0110ed51aae008933a8d53004474346a180225182347c01127fd03a600880e88d03004447f40e58022039233cc0111e3d038e00880e28ce700443d2466b80221aba058c0110161198e0088f6c8c5f00447b1415980220562313c0112775171e008934e8b870044964459180221f7a2c6c0112511159e0088680804b004401245598c8a3aaa29bc3b524dd14a60e681b70b7d13ce01d847c897b17c41ca820c896700142598edf1dde0c9474f44b39d760c8c1938ea688cb001411482351da90a76031829b8cca084213bc217045a38c2136c0051dea3b6c10d8e34833304bc0cc42578f8e0a841f841dd87ca0f5c1a741db83d209b20c9c011032601da0ebc00d25cd00ce0eb868f0066204a06bc8e711b500460ed84f301ae004414d40f58c7e1fa2008c1db09e603d414e801104ae0732008c1dd002103d607a827708c7193494b4277897a00440ed84f301ea118c232829d038651949bd82770e6a20d448386530c5e12cca1f8538897b076c27980f508c6151498d84bc83bb0bd40ee450785e23a52011c435004513361d9926e856f10dc17a893e83bb0044205836501ea19cc21b824d254d00669d786528023076c2798011056e00642a280d703ba183407a846308ca1fe44c88a1f14b2243428386ac856f1fe426641dd856e3a2c0ee932c8a0f18bc9d544d38152039a266c0d713950d1e201947080470ecc0294011856e18b41a3840d003219e43358023002248cc382850d0d5206aa14ec0d7053912ee2198ea2868f51940c684cd0c4e486433c866b0e061924269422f928a0d1c115822f042e46121a3c34704325282259c6330c622bb2230c1890f8a10cc42d401f8876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166c3a441a788a2074c007801d0cfe032c26f80c7111e06340d481a70f8e19ec33a81f7037e06f4390860301c214348ac467f88a21da43b5807f0cfe07dc2cd476b88a2074c3b4c45106be10042278687911e073233fc41b03a9166e40287f91525095e0f181e5081e113c12b44d58c6a3d22267c3ff1cfd130e22782a1244502261778088896f0364259c54f28024fea230c58322c5114678e80848803078c0ef840f051a00b21afc18f0f8e0d7a102c85b01b24872003c203040a001a132c5c904c90d5e21f94ca85ef0d5c3de834e85831edc3d7835484cb20041328084854b1594343426588920994152841103ee072a152c26515c6100400b80210e6a05bc53a82a502aa286c200800f003a261c06382e90152414a152c73514ea0e9c21083f908920b3422588ad240e34c44fa80d10582391a132c3b1010a19d40f0867f03ca0bdc3bf87ab076a22e41e9839104ca200457f42658042005c0b58085117210443fb8ae30c6e286c20080850fee109c45c841107a6078400781e3003a0994063898720d63c2c0db88ad208a250c3f3870d054a0b2c51c42f7810a008400b82f702de10040f0800f03be1144208846114ea2b8c57f878502aa43e4882821b01063f82230c0850fee2ba453d815508c24c0403d898c88c307940ef8125025e0d5c3ba8ad888a30214010801705ee05bc2008451001e005c04184610fee29d4854898688c32bfc53d8a1d131a10844248f7088a32b8c3fb8ae885ef07841da82f7072d100640089c086d30874718431d8c6a4a6a0fbc18f03ed0b3e3fa8a8c84c7200c3fe8afe84b702a40cb41f78f92111c911413f8c5a166a044c2ed141100b601683b901120f4c0f281df06a21ee401683b9027d033e06781f70ed2441a0fbc3690ed645d2067d19f0ed64442016c0cf0059051e53d87f514e100b60448439005a10dc4e789cd13aa10d40fb89d8805b00b40a341f783c2077c167820303d244d20a3c089087610dc50e843514f610e400b802102d2054451e8017003a03cc0fb898c805b00b40448437028e022400b8439086e0074079800f04b6020c13181e103be0b3c10184b7226a03640f4896084c7003c00b808303c2410c4ac425b811210dc00b801d087203cc21a800f0042077c5038a75147e259412382d328ca0ff406c8461212e051418e9086828f280421a8437144628843e281890872005c010816902a2051c42a9312828f10d421b8a2307460c141fe841f111620447a2844d220d00b60448437086a10ec21c841f005a033c50d8aff14a227d453a84511471033e0678089086e10d421d841f0f86051c0c4863504b6295450e8a7b147a100412383051022215494d425b8fea033a0a3c0cf011210ec21c87f513f5033e0428089086e10d421d8439083e285c57c89ef14e228d42288a4c805b1d74797800f003a02241e987dd0c52033c302802128ca051c21b8435087610e420f8263005a295453d89fb147a2b0c4e38ad907fa0c140c48247033e02bc09a88471cbe2282016c021001e051c12d89d5147e291c4d080af005a35fa12dc7c507fa096c4f289e913b2273c4c9819f060a091ca4a425b87fa1f140c4825b136a28bc5338aad048e2bba12dc18907fa1f140ef825b144629844d28247033e02bc09a8847261a412212dc18907fa1f140ef830508a2267451693dd026a02bc423904904b6412a228c30503121f149fc8855285d098e0448435087610e450e8a05139a281c509899727ba00b601688468113098c04487c70f9202142288a1b143a1fd450b44518112098c04287c70f92114457f87f915e1114604482630f92077c3f98a5503d23b6c172898c84c702241ed895a8113003c0f1801703ca0074044840f111e0fc405080770dd2456406740898112078c00b81e508a222f2044c4b30112286c20480850ffe285a09fc1e103be08ba044c13f0966130c0f081df045e103437482630112133c26a85190dda1bbc55e4089801e005c04448bd87e20634131807684cb02a44c34263801e0074063413f898612cc228840904c604fc5024263881a003c00e8265018e098a132c1e103be099c13288bc84c707840ef88bf04c60ddc10f9058917f07840ef90691f46086c82d44b383c6079425983f08987028491184c3117d244e1118fea917f1d84204813f12c122f67f28377044a44d209fc451081a10240f081df027e0ebc381c37707273fec10d9174827f07840ef813f06ee087c11b8fe2827f0084007813f03c207a410b822d07263ef2261c0a12446103420484c30ec20084007813f03c2077c172839300f63eec10b8fbc898719ec336870303c2077c8a5917d08a208648cc44b3801e005c00e818d018e01da1cdc1e303ca102c6308c3d07e10d7e21c840f24450bde0f08017004207940b594d902dd09b640087fb15fd04161af8a8c810b0214336800f03c6008433f81e5020a07240e3813f0b9a1df4136845508a6113c17b83f10f9212cc52a8a4914a226844ea84330c7622fc3c7814b02a20e6c51f426d8b9a00840078105039204fc0f0801703be130c5248961117e09b4041807b1f823eec10c8fbc84db003c00b844d08a2020c13644c38b9a00840078105039204fc0428017098611342288083117a04b4136c1e103c607940ef8e5d07e209b413b8e9e917b003c00b80830cda19fc3be8021027e) (ReplayFast.packedGroup 6 0x1cfc4b149358ba2151c4b7492f8ba2278c2a38f1d0e6a275c4ed873f8842185c22c845d09c2165c426873f0169165e1fc83ad0b2e1382496c44504c9249640089f69173270c4018ad48d1f1dfc3474843838a26c2347c1550d1d204e0e289c2816f153c05b480388b2117c3ef47e188b2117c4bc87df8c2604bc047947c8ecb0c24a1a47618cda23c42d1474f8c32116422f812f0e93023c78c473b838e07244ca47398836099205bc45908ba4fec30b80b68e473a8c55a47138f86062422f845d0c72054c12a8adb136e18644528723108e10ac39a873884ab18e40c4845f08ba09543894739934e3c6453447238312117c22e85e510ba06ca38bd3130366109454a471391e21aaa36fc95101fe267c38f93948db3117c22d81570b4623e442e8f888d7f04bc2bf46b18c721aac47c885d0836099420f8ea28d5f18e435588f910ba12ea356c44104c91aae22f845b02a6168a354c75d00511a8603d83af03051a0e20492c08d03009c5d7467f80f60604421810e8ceb02ac07f80d905c24872339c4e128de0402336c45d08be228a335c55d1269198e30f87bd0f6e1f741e989368c5f01ac48b403d807a4ee40a046278c6618d464e45c78876103c314838c8b7b157438545918b2237bc3ff8df08b231fe43f98dec8b1b18f42ae93188acf0174358450d8a1a04b40988c188a1b2fb40978d5c88eb009438287010ece4d5a0f6c6dd03d9114634c86df00490e4e3418764801f003c3f0438d801e16321c4c00f0ce50dde00785bc86bf003c23a431b801e1c4a13bc00f0e7109b6007881284cb003c3ef4263801e1cea11fc00f1e4508be0078716842f003c11f41f7801e1b6202bc00f00ad079600786be83c7003c35741e1801e1ab20efc00f0d55073e00786a8837b003c35041a7801e19fa074c00f01d105a6007868081cb003c0724159801e19aa0a3c00f0cc50416007862e8113003c0ac4085801e189a02cc00f0b8d00b60078590804b003c2b34021801e009200bc38d0fb9003e0078451002e11240de80210eae074a010c017001e1144a644017801e069c4b5800f034e1f1c0e780170e920d7c21a844d0cbe0ddc1d48964801f073c007802d0816008445c8021039e003c3a480170cbe0ddc016840b08ae10d463086e9014214341d4814714e900860e7800f005a102c63086e9014214341c9892c803b087c1158fe2801f04141368939003a07dc0828017004202141da8a5b001e277c0b4815103bd003e0f0800f002e0794041896b011201ec02c82771021077e0f0800f002e077c041896b00f63f4410b8fce803b07dc08282ef12720214132801d131a1fdc4c3401d801e078c00b801d0f92111439141f7820a07dc17782d712b907de513810505b225aa082c105039e19d433681e1002e077c49c85d1266e1b5c9a64105802e00843b0810504c60c6c0fb83d3071107de18d8017004207dc0b441058ec2005c0108085045e0ed40b4874f020908be04281cf03c207940ef822f069e0d541e987ad126e04123b0c1df03c2073c40187612699200e0e781e103be1efc3dc87b306aa0e5c067808514b629d44018a708637110418d4749839e078c0ef9333005908767f6821d231e086c81d421d846a08747fc426588a209920dec449020b06f4228810486371ea43cd94470635095e1fa825688a70fe42cb947c839f1d240e7845312491d263a48453a472114a3a4c749039e24f4082445385fe1154229892f11721d22497c92f039e2492497c92f05fd24f622a8453117124e63a487ff100a2a32497c1e103be1154229850d0ec23a02496c9250e91098e1319352924b1ffc3fc8afe9173072445c80848987458c301439b8abe14fa1c9c3b90109073e228839307361f1c0e781d305fe110c911439b8f8e130a1c9c45308320c02167c4430801098e13182cf15250dde0f081df06ee0e6c1c948c99cfe4ec467247e985ea4a823f0c40f00ad1e5631487e087174d449c787e8870b0e2c1c283f08423077c01282530b86417c10843118f2a0c441ca456d8ada3a5a3ecc41b19751a4e34986910fb122fe006800902dd22f635c927a808f011c00146bf876a1afa1cdc2cd07351cc63e58730818318ac06041998c26066202cc18f287500c6018805883b312940ec488f8816508a008c00d0021133621a84cc9093135c46446f98c521be2408c0051c591ff60028eda863f0ff418f43c588524ada0f5c3c503d503ae21480ea8f770efc7194663887a198a3d7c4170f751dae20992a2856b1e9c15a46bf887a1afa355c6430d551da61f38a868e870a04638468f87ea1d0a13dc18d04f501ce07680728d0f10649f2467f88821a3a339c40f087616362c692968b7b16f438f82130ce519eea41859b8efe0ac218dc1e1063514360f181e50f9210ec1f844018f8e4ff2136c26d001e005c1668083073509b60f0800f002e077c10f822b046e020c7f1410584da04121cdc1e103be08b61bb8217045a3fc21afc39b0059095e21294051f1106fe1cf8db0834f11443e381a7083206fc91181cf04ae0e6a0dfc50d08a206fc1af844f080201fc2ab80990b361fe4170820513f5166e21b87f9147906fe0df850d834e10640fb84510a1a10ec0e9450d834e10640fb84510d0d069e007801d0cfe031c44781a7089e00b20d3c00f003a19fc063888f034e11140dfc451037b)) (q (ReplayFast.packedGroup 6 0x2d605b80b50b56201456f40b58836137405a80b70d5e1aa4303837715be191454446a99e5e45b434c826d1e5e1d7422f845908361374357857d11ca241c3ab80b715be1aac35445ab9e5e16ac8b646af955e2b2c54086458c8a171a355cf2f22da1a642ab826d12f91aa60da89ec816b106c05b845908be1174274916d1e5e1374374875d06ee1aa42d58adf016a2b2a354c4e906ee02dc22c845f08ba2bec56d80b58afa152c05a88e88b571a6413643cf8b560f3c4d645ab816e20144df43cf816e26fc0d389bb0bfa1fe44e44377816e0ddc567860f15710dde3038609155d090e22c845f08ba181c39f41a78486044c0d3815302aa0ddc4db8995134e0f3c4d694651386511c3fa89c8879f0ddc05b94c886ef090c08981a706ee05541e7880514ba16ac54787f5288e2a522d5d3a115010f261e48e96879f090c08981a706ee02dc0e9437782a616aa0d3c1130486069c1bb83cf0b57070c4f594650ffe27da1e7c24302260ddc40283ce89ef1eec1b743cf95024e843ff8a8e879315bc0b44377834e26dc1bb880513590dde4ca837707910f2e312838887930f2c4e4864d08b6117c31885a311f2227ca3294471e06270c4d3877f0f8616ac1e483cf07520dba1e5d4650fea270a1bbc60b28ca270a0d8c64d0b8d069e22d845f0c62168c47c885d11ea234c0c4881303663e2498983cb0e4a1814304860b034e27244d689b10362270a0d3d313034e2a0456d8aaf15aa06c632485c6834f06cc21793130362069c38b94651601069e069845908b60ddc0d387b5090628ec55f8aa30c9248ea241c64907110dde5478a5d145229f420d86f906ed069e206897312ce262437c81a688db106c3168727027e011423684830d361f6212ac7bd0fb9090e1218113816e044a121c7f904aa13dc4e480b7137e181c3188255132a116422f845b1d261dfc2d088f110322394484857f0ca604c44d186a913861054121854b13611aa605b87ff137d13de27b86a90d5602dc3ff89f08d571ffc05b880103862a22354c9f7016e2bcc0e18805151d19b6101837089ef13dc33689fd100a070c54a466d8c0e18c422c845f08b63cbc8b687570eba1a642be88e311de168c0aa81a713b513de05b8afb0eae27c212ac0b708be11740c4863902a61aac47c881910ba06cc1e588a70c0e044e03f8982816f172405b81c90226095439d89bb0d5e272212ac113016e071c27b825513f913de27b8613030e19b422c845f08ba1f1445288e30d7d095633681130b922bac0a982548cdb044c2e4866d0c7618e4575466d822602dc0e385c913da18dc4fe4113816e07240e384f7005a044c39d874f13ed035e22c845f08ba035a12ac4f70c26061c05b845908be116c2d1872511e21f0c4728b010d5215f205bc4f70b9202dc542845908be09544d681870c2604bc2bf88e311da481c428866d152a3c641a3819b151e282c1de861f0d0e3a8c4f0466d88be11743e286371149095627b85c9016e2a140e289e10d5e095454a86b1151d13de05b866d09ed1b7e35588f910ba3a8c2179239145119b62e687128b57117c22d866c822720843bf802d0b92117c0898ae502a6520c21792391475044e2ec85c90ba216ac55089bb12fa186403e871f1462155406c82e10ec2044c486946714de2ad450a8099034e1bf477445ab90421dfc31c87c30312117c22d845d02a616ac47888f91146217430c86de8e27072440185c915962b6c0168ad5038e1c4c4f54803900617242e68acb0d5e071c4f54803816e13de2e68a8081af183c27b80d70afd1f8602589e08ec310a40a880d9125d044e22c845d02251c9622f845b0ec11c8e797841b1e0d12b694985a288eb010448840b79006174405b89e31026172455040b78fc2200c179863d089217442aa807d095a11d446788d50132481c41b872501a602dc30e84df0aba49347748f0f0b7a3bb493e835f1c7e391494f88011b8a072c79788de816f02dc4f385c9084a1c8a401c0b7117217345578803108522e63fd8801038a173445c8217124a272249ec63d1dfa03c478785bd0e3a369249ccf0f126b482c2de47e18b9217344be87e1102607144aa492fa14a0432492c80315b519b63369132895b116422d807d0959237e572881313ed234623e847b001233ba3f0c7e112a11cfe87b857e88eb01f422c845b021e12b44688830816f1fec05b88df1002249423a8b010c7e4dd453b842502a248e451d898900fa0364852872488eb237c39f845908be1174797916d0eba1ba423a93a1125e2b6a23ac73f016e06b427485d108e924be30784f511b6239c2be4475883624b431f916d1e5e1a643e38621031a4e84731876708ea09b413b84510c0615dc00a811b092a06ac9e481ec924b200439f8621016e17445538aa308363cbc356892d24661a6452f8a2b05be50341368a4504ae2a8246fc5d11249204e31c86ab252634c239fc0b7035a4d0a05bc5d108b202dc39f88130c3e07144d78951124a0bcc03e87fb13921a1c4cc86ef015a237a492c5470a9e25ba409c8010e7e02dc409473f924a02dc4ca841b0ff627f449689d105be45b435689db1e5e1a6431085d10892116426e8e6304da3c1c13b89ed02da0bf40aa9108816f02dc39f87fb131d1cfe05b8935125e111c39f492f900224bc4fb473f8c7e1fb440080b71312187c3cd932d12ce) (q (ReplayFast.packedGroup 6 0xdaa354c4231a7504863ff81208c8b09cc2098309076a4d744548011045e039405d4121824220146ea45eda82a0ab22f2c7f91bad0486090836a86630bd4198428785ca38420e7c2150c9a4a6478184390772073c3d985ab27c207c414388808b5710e42ccc2fb053d15f61d4882a82431ffc09045098ff233ca269ccf309a63dc2090c5092472048428481c31a72511c6d5864d1e061dfc61b857d1af615d41d18305108e2254406457d81a2511c10a8dab1a72044c2ab8439077201ec10183a928ae460c14b936a8a131fe470a445f8ff2328a1d2c7ff1c290486090836b80fe044a090c12106d61ffc91c8e1486d7044c3ff836a8743216c06c842f048e2164442947705590dae6508d3906c718d4168c557048509160a8872c84870364217807b05b23ae20dac20306d5062650c942f1a19048608987f900fd044e1218b5303122d0c0908b83036a117c122862104d6044a121c24502422e0c22f81131002111439c8baa831304845c1845f02261cd45ba824316ca0e7c18283f5048a1084168844b115e21dc445836317561f0c9fc818907410d8e1fa8f2f22da1d74374832d079e44fa16dc41904c909160908b8308be044c12288011756187c13542d784060e9416b9174848b04845c18b1708be044c39a8b75084218fc5a18245059a090c5b2839f1b622e6417e8801088a4e5438a8bab0fda09a40ac4245962e117c089873516ea04845c184210c7e090c5b2839f048a2d4c4008445272a1c545d587ed02b20bac1348db1173109160908b8308be044c39a8b75073e0c141fc818708420b44123844b115a22843e18f1b0cc62eaa121c1211706117c78e81b590022eaa090c45f0486044c0da845f022610ec39a8b750532514410183a902421154089845f10421cd45ba81c7165e0d6484641218226142416d845f0e6a2dd4101843b08160a64a28842910421f2414f83630afa3bcc85f82450241142622f81130e6a2dd421482991686091c17d836388be044c0168bab080e18640c387c308761cd45ba829f16ca0c1442784e08227117c5d687fb1706044c121c1c9162d044e5d687f31756117c0898f1d16ca1fec5c1946517424f74423920704860d8c17a8b5286c72eb43f98bab08be044c3fd8b83038e2cbca328ba11e3a2d949ee8847240e4c4c4a1863b0866187c20c87dd0eba1c443f3850916ea0c141b1924a8a132eb43f98bab08be044c3fd8b83038e2cbc219946517423c745b293dd108e250c31d87110fce1dfc9038243059a21fc30f84190fba1d741db843503d60ebc9254243975a1fcc5d5845f0ff62e0c0e38b2f0c7636341214113975a2d0c08987fb1705044e5d687f31756117c30f8f1d16ca142458b82e7022515f6092812d025e2d945d083b90bd914260e4845f975216642848bad0876117c5d5857d0b430e0422cc64908b115f65a18509175a06d42be8b170a122eb422f8bab02f6085c5cc457d975215f42ccc805170515f62848bad08be02dc5d545098ff22ea222fc7ff175111763bc929a88b700342bb4097878e4f3404b44598fda1e440e743a1838a2cba198c3b929bd09ae731827684874a6c5ba41b5a4722d4a0d3c62d0dfe142426f883b018a02742cc851c8227103c1ff946527161f745d086e90eba04d49ee81e9109a212c43d888d066209aa06bc41926f611ec44d869f0fb502d606b80b50226069c3ff8b00816b0e8406b82431096214447380b528ca06d456d40b5816a044c306818708be11743e286330bc9090e1d0946501ae044c12187f915b5090e06b80b50226183422c845d27ba090c52b8e8b265a1ba43148ac50a9613d446d88e7036b02d4089812f0369090e05a81130c66061c3e282428743035c32281130ff22a52121c12f0485035e3228113016a1ffc06b859d0bfa4e6c2ac87990afa0f742228a291cc6085c53e817b14160e0413b826d84da0e8418d40d782261ffc32280b50d5610ec22d857d28ca2b2c2d5932d1d160ee43b893250bce18a4044869d156a0e041aa854b142a049405780d688b7191408987ff0b421aa4089845b0a961abc4fb86d907a229da357c3d1042e279c36c8a6288b71aac354859b08b51aae2d086a9150a1b7c4f045a18d523a4c3bf85a1150a2a3c22d81130a96085c53e45a19d261dfc35481130d561abc22d85571311116e05a81130c1a117c22d87450b411abe05a81130c1a117c22d81b10b42206448486530aae152c4b946ab816a044c306857d0362519455a8acb0a9604bc329931503691aa608980b50c6218d42be86a913da2a1422381b10e8e48e40e78ab514620e040bd8a148d5317f43f04645900a044a2d5cacb1496044c05a93dd026a212c47381b488f31e743c9802488ef106426e43c988ee11e418d83c9037a20943f8448d891a137c2ad8eea890706dc29e43cf8132049409f43778c8e02140e040cb8c9218b43e3818d042e3cbc8b68e6304ee1d9c3b6845104da180c2bb801b001a046c065813e836b116422f86070afd02d605a81a78ff2044a05bc62d090502d61e781a7016e02d40da83770afa1ffc56f85fd151115f657285fd151d0dde05b8801100a2bca0dac1a7079e02d458080b70ffe2bea091c57302ba04dc09140b5883602dc22c845f1e5e13743ae80b515f62b6c303857d11ca241c1bb8a95131e155c0e181b513f90dde05b880515f5) (ReplayFast.packedGroup 6 0x1252165c2f11b86153c20c892d1bae18f430f8f1d04ee13749198d530e3a372c374860f0596303c05584cf0dfe213406988dd09f213ec23584db073636e2165c18d083213746e5861f04ee1c7478e8d532466394c4968dd70c7610cc3e381311de2362c21e820b059624fc142813e859709341f8915f04160b2c03d80d31d710a8e6e185ed000e044c0e28c0f01563c746a984cf109a20cc17886ae8313044c6e1854f000e17b430f856f1a2a1c4c63e82a3181e185c0bd8189199e1ba436442a39b8631f406c854f0c3e106c3568dd714321c4479386ff10aa21641e083cd0132222c442881b24661f7478e813f05461ba43ae8d53024a1d2c113832c8d5b370c63e841b0d5a1afc6c54713800e17b46e181130ade1ed460780ab1e3a354c267884d10661abe38986ae8f6b07142f64159870205623bbc1590eed1e4630386091be51d861fc83f517e11d3e18a8ce3027d1bee1c082771ca607843cb87768df318b413546e58f2207820bfc13102fd1b7e03d86d9875e0602354c6fb0dea00922f6c11300fe17b42f2c8050bc917b60e981d50eae001a2dec2ed05e6333a2b7c2e105e6345227bc66922d10f1612380d908460e7c1e2883c8883109c35443c98f92193474b856f0ada111c1e440eb8ff230e200fc203054603ac386877f003d004e0098c3884fb09d413e83f086d70dac05680ab17ad0dae67080a918490cd63ff807e818f155c37240138ff230d2003c1130242001c00982f305da0b846ea8cf11a72071c0e48ca1186e48e43da8e148027001c0098dd5088248e41b5401382260484003836b066a071c65092391c2a10cc31d85d11bd201f42aa8eb901a618f478785bd0392173438e8495123a004c00482c7018e1d0a1b5c0070bda328427b8d390242044c3fd836b1c2917b600384f70242044c3fd8e150ba237a403e87351b560e9c0e285cd186e381c1fc86ca89ef001c6ea874f194234e408984f71c2a286442a883502423c9c1e081c90b9a30dca388e0689ef001c6ea81130e9e32840908d3906d7174439a8de90db236aa19ac00702261b7c6ea82ef000e1b7c6ea83351a7248e42204335800e0cd465081130dbe3754090836b08831fec70a436b81b2109427b84411b560e9c0a880f586d606bc3bf8859240e03d444288ad0e1a17b227bc0d9126e1dfc1b587351b550dae21283a702a206bc42c8857240e221444c88ad09ed0cd600381130dbe37546fe833506d630dc1fc93fb106a22bc91c8e15084e3e5a19ac00702261b7c6ea8dfd1a72108c1b58c3707f20cd49fd46df800e044c36f874f19421d8461b82d91a7248e470a87b505ca33c236fc0071bfa0484089874f19421b7c69c84370df238543b08c370c2e1ed467893a9109a20cc2a78f568f6b223c19883b71af6097c6d547618392048237cc1c90df230da36fc6df1c2a1d8450c46df8876072436f8c368ec3215441a81c9186e02ac0cc85cd1c0d1be636f92391a711b7e05580d91d820364416882f282220d41e08e7e88b7109c2128ca2816b116c2404033816a00ca358c0b5102d185612781f6800f200400344d3884a108c629418981561aaa003c6df000e1ac2084cb8f02d502962c18e96800f04843b08007022648e42e685d1080e1fcc6f58e0900fa1554365839d111e134a04dc07d1d71001e0908761000e071c0c48113080e186431e855d09be17342e886f90e8602647358e65108e213490388330212026c1db8615013610d42058457059a02943898d1e8e873ba49ac924c8df318f40048949127106262e888210bb218fc21d81c70c3a157422c85cd0f661edc77681890c2b52dc68b893483134dd421d840b08ae0e2c0468743110104266298c8905c21c4a052c0d900f60b64084409b831236b469d842b1d6d001e003876102421d3c04d92390f69026e0899239214e213446e8847240e02ac30c86eb0a9e1fcc3f38ca30bbe4a6c6d683b7111e1c1c06686592101001e089876102421d3c00387b501561be43f98614800f02d4089863f0bb24dd438687bb1566349c6488d9d05c210bc06c8151035e215442c8835110a3dc4732848f05460ab4387809b014a049c00347bb8c7e4a642ec831b0226429c42688dd1066211c44a9207015618fc9ba86190f761fc43eccc5302f631223ddc8210efe18fc9ba81130f761f643f8c7e10bbe1f9e37588628fc303fc94d8d0c8fb3314c6378c5f08520e8c18293308f7718fc9ba838b0876044c14f83b927c20b3439d85cd0ba2347c6ca8d9f28d91ed63f98dfe8ef304b40978d708ec3048408987f3187218fc0e38bc10ec248e45f14761a6ea174460086d918351d3e0e381208e7f137c059860308d2231239dc07d289d1ac636f86b103951c9e21581510e4b04bc3c74717909a20cc38946b182421b7c60786b10fe6375a389c07d29651ac608986b11b863a4c3c887c90c82063c30e81130aba137c30185d10b9a1edc8b185771b72003408d855505220b22358d0a70156153c42687f31066375c91c8d1505c21ac408746df8242072436f46159bfe153c69d8dff05c2185437586aa8dff487473846f98fe6328a36fc36b02421b7c3f992391bad1b7e0898c7d1a2a1fcc6eb87351b161abc36cc2e100fa15543b046bf85c2153c3b086b180fa1abe2e88db88d570364085882d105e481c46c931701fd0dae0e281218242)))) (q (q (ReplayFast.packedGroup 6 0x6ac2dc8e4f024a4cf42be86350ca6241448492071082216c94d86a119f515f63fc87910afa31d23ecd2db25fe1df447587c08f77093417a888f0f6b0a3405c8822828b10744a4814481730a4c34e828c814f02e496d80a70e41094622a808484134bfc39084f504a1059e104816726791d662fd875907e11e463ff8c568ae315c43ac93eb00491d96182812d28991d8631982a382620a8c329455990821a82136c1310ca60ca440f890e810b021428b88050ff22e249cd83dd0ab21e641364517900a1ffc5c3446d900a11b2042c08526f6193c402855b08d902162e28085100a193c28b947f08d9145e327855a88db1fe43ff8ddc810b3a0c402855722ba1fe402586430c9e1ffc6ee862d0a2e09dc248846d010a02fc2df85cb0bf215cc2b081690a7511b602587ff1bba18b413b849108da3cbc20b864f035605342e587b9266e15841be8dbe8e9713ec2ef865284db0e04136826a8e2f36246c3846b1b091c4e208921488831104074470f82ce057c05e46ff80da16fa378d2e90fdd1b563548e8a8da71fe464a46c9825e37e235fcd831c1e4f7461f42cf849a0b3a357c03f25991ab65888b8d27ba2d7a355c7f9174d1a9e3fc8b948bdb05a405e44418322529a18dc4df0a723bb418d40bd888202f401045c38db62c540968b628b7b47ac9ac829484a30944149456f8ade02722c4d00f230608848ca456f831a18ac06284df09c5156e02581d28a2f18b43ce82768a132e945ce846b172513e61da876489eb1bf437b80248883110401044e38a2e162428d44dba01e134e7fa84b7844e40c219dc00506750df69d281d90de2471205cc72100720df2042c0b90109117e36986d50049116e15c933c8883170c2714085817e02121c6c037027d0df61288294840b181c10243078c0e182464742058c1237e20f6c7f9037f1ffc65441898ff21ffc5d94013837e00cc00394650226193c9bd80c7003607b46c682cd002606243fc8e0900f652040cc41ed800e00cc0df946502264dec00d81ed0c9e06243fc8e091b5a04bc03d819907524aea0f6c64f0036004a0dfc00707020c1c01941899bf6004c05581be829b00540048144803700cc0e4811300fe155c08982f1000e00cc31681130392062400d813f029a103c1be81ed086e0f120f6c07f0132117c10281ec86fb001c05b8032860f10ec22c41a782f2043a0c4c14d022600cc0e4807f0312351c003862d2716006c09f8285013251940d3850910720c1a0d3c5570225062601980070c5a113c0c4401b86fa00cc00d8437034207240a680070c5a0634207811328ca5034797838d054e069c1e2c25508ad069e3b3938b0d32103c8b294650f8e11540d386f3001e0f14711925512450f160828147041604641cb81d70289069e3ae807f1a8e1ba409280c7034e1e4448388d911ca06fc1658509015a521c27d438d85ea09343d7437d8066006c21b80070c5a062200dc033039205340038113003610ec21a807f28ca155c6a3845f0fc2481c48283078596181c32942cb8ff238220d3c7910ca5006e0d080330392001c0d382cb0c5a063420787c728ca50349c586f3003649b493c855b0ba5006e00d811906f90b2e08980330392069c003862d0312053403f845f0a1206fc26a81ec837f1fe46ff41a7800e00cc3168189034e06fa151d2810d4107b63fc8d3a837f049401981c9029a001c0899465281a01fc2ab8d470f22117c32989051212481c420885b0d42340a0c4c40f0c920e320a6c1c30065027ea6280b2809f0eb4096941a806705340e580070bda00cc10b809f02260bcc78e85d1127a1734220804e829b027c01985ed000e044c1798f1d042e053204fc09f0066044c00385ed26f616f478e8d53181e15742e88db90b9a15540e58143025a24f417e90c8813f00cc2f680070226106c30f87c71e3a3cbc9d087671aa6372c0c6863d0aba137c2e886031b723c1c2bb8555249a01f40988015023619747e340338226001c2f68189006606fc08980072472174417981ed1bfe109c04f41ed85e61fec61c8deb01561c5c9fd41bf883624b41798f1d029b4e840e2845b0ba2013e3fd8d7d1c1237ac1fa83ad0262112c45a88fe806700cc00385ed022606242b78d270846013c04fcf1d1ad230941fc8597025a0eb4309844b1be622bc3b7883526ae0dac0cb404f8066062400380cb0ff637fa019c1890ff6044c0c4856f0066153c027809f187234ec25b8ca2813f062426980070bda3c74089856f0066187c39a826b05fa03341b58e67013e05345f18d03195e06fc686414d8ec203642598bf117ae0f14600409f8fb22f02027c0070bda3c74089856f0312013c2208c391afa185c2cb404f800e17b4089856f0c3e3a4c06884470d0e1cd422c82fd019a0dac10a876d0f6641c48a6855f26d61a7445f92a5269900ce0c487fb000e17b40c481130ade187c20d87dd0eba48cc374854f1e3a137406584411a7635f470483f50c1e071465180d90d560264056809f027e33cc09282770d4e0eb422588ad115e22cc903887f1116236441980ff035e1c3ca2c8333021a177c027814d060e00cc27a40cb8836137406541899b86044c00385ed03120a8c63e82cb199e02b42de854f2472375c37f80d3039618f430f87c7031a3cbc9d0916d0eda1d9c028870508a2078c0f686030a7e15dc2af839b802a) (ReplayFast.packedGroup 6 0x2340a1850d21ce434411e8fc6810f172c026937b010a193c20585610702021c3dc86d70fba1ae4617408780e201341c0808701733a2c3b886f508f21f02043c5cb009a0214327840b007201c4a68808d0542220418c828104ea376c227800d0fb61004039d453243d01c62e58085009a4dec20583b704aa088c3df85e90bce11540388e4f0dfe0832038c70901710136042864f081600e402687bf29a201c483080cf1dc6376a038c04d0f7e00e4038933d02ca376a038c08500720134327840b0f7e53442e5808d00e217f42e282cd0c8615142b0808709be1ecc3dc88c101ee04741aa835126e204946ed811900f601cc2f687131532150c069810d105e20c441988351082242c0c18653075218cc6d38c071e3236ca08ec4df0c860a0413f91eb117a4fdc294854281ef193c042840b007201343df94d10b9601c42b084df0a8a190c16687b30b8a23042fe87d900f6021c08e8542810f16e42938ddb089e036a038c5cb010a193c2058039009a1efca68808d0f7217142fe8071069a01ec2a98e43206e0afc227800304ea47ac19d84e3203a15ec7e340718b96021401c804d0f7e02343d985c50bfa050c3ec834d0aa60b246ed85b90905013601c8087009a13e46ed404d810e172c042864f081600e402694d1011a033c03885611c5e2204002827503de376c22783f100e60c2c2f640718b96013404680cf0aae01c2043c039009a171404387a11bb61f047718165286a1d4c076933d05361df2043c5cb010a193c2058039009a534404682cd0b8a23042fe80cf0aae021c2b0807b1102376c2278005050209d413f8171274e03dc08ec0d3021a20bc41988351216194c31987ff0d7d03de32185cb0b8a070408e85b90fb25172043c08d00e301ec26d404d84a2172c042808d0f6e0ee41db80390bfa102c3278643285a155c1c284df05260d3403d80871bb6147c226800502e201cc026852b0a4e06dc36685bf0ae615c40f985ec809b33540e085b90b6a013428580f700e10e162e580b9811a193c2b080b884471e4c11141a58b12304411b81a4869b193c2c842238f3a1ec4111433d80060afe15f900f0436460a15fc2311c250a363ff8d2a850b0cf41f842238d521f6a10fc1630fd1077e17a824d08164d141a041458bce17cc28e41118cca0442023c19124b100e62e58085007205143168f2f22da4dec205864f0ac21c243de87b908ae0f7c3d78289008d05162e5808500725034a32916d050a04fc9bd86f51e5e0a9c0e182f5028a0a0422a8767070217f432785610f72077ca2d8880810f01ec04340cf92664e249a8820d271e50aa053c6350d12216a043d34d08ce244c7f140719f52088c7d04039810e027404285fd007218ac06283b904960cc40c6840b09be029c14f8207272e0f7c1f193e920820a3437b84f5069a11e43e085cb0b6a1ae485c808d00f601c4067900720121f94104c7ff1b65029e2e58085010e113c01c809d026e17f413983b903861714198818d0816023403d80a70f42008c937870f20c20afc1c28e39102208cc72440a7817a1514042807b059a027409281c3014e034c2718607021a20c441988411216060c32983a90c6618d463a40bd8c560314a14935924f1029e04684df013a18ac062818d014e02f49ce92db11d64d4493293a705022202043c039010a0ee41988087040e172c32785610e12023403d94172002403c0d2c21f1fe9021e04282cd007217141dc81c3066217f40d285cb01a6201c32785610e12309c043807b203a0434419890b0ca618cc31a86270da611ac64641a58b9602142fe864300720ee41258331031a102c32785610e12023403d900f034a4f84164820903be16c413f81a90afa000c35c8233206106962fe8e450772403c321818d034a37142fc84e509ce08bc249853d28b615f47fa86b9096d082616481ab0b72245201cc0850072031404e83ed0411138e3ff87f91c1d0fb620587ba8413021401c85c5013a070c0a28643010a17f401c809d0c5603140c6840b10ca029c2718365011a17141f6814d24a2083496d820911d61e743ec882300e24d32271c5fd014e2194321840b089e11542e283ed24a24b6c3ec847927d61e849bf43ed8922476c3e583ed000a13d414a40a790ca137c32184e30a764cbc2fd84910af901c63ff87f905c2350201cc5cb0072021405381c308160d94321818d0c9e15843848071049a10dc44780ef0eb2023403d8e4507e249143db85bf092214d495340718e12193c2b08039010a029c0e1840b06ca240c04385c5028a16ec16440398c9e50fc042840b014e0d94321818d0072093421b888f058e1d64a1b87b700e21bfa01cc5cb0e12171404285fd014e063420585bb08ae0f7c1f18039035206846e284e50cee14f496d92ff0e4211e43be86b90f8119de2dc84930cba0b222ddc5cb010a102c1b2942d0f7e0a4e04680b980f640047fa8223206100e605c829300721c0433b81de814f193ca1f80a7010a0bd40e18455034216ec968806700be0b242f5c5cb0e1116ee04285fd014e068422a82f50b8a172c384808d059216ec2dc87d90a7915f69e08720814f029c04282f50bfa102c0e184550b8a172c0a28709011a06ac16485bb0b721f642f540a7810a070c17a818d0bfa102c22784550b8a172c384857d0fb21e843ce80a68afb17144038fe90a7a)) (q (ReplayFast.packedGroup 6 0x98e2bf83c310c107de098878c83b713ac2bf407189fa0adc038820b0d51059e17381da821b0ed43b893e9275a04140fb8052810b51946974019900a021400c8285273204320afc7a1087a063420983b504c60c24125844d02ce1e2c012815f03ca5374a80802106a2094c19d42858032021414280390bfa1fe45cf8ce70972519422d81c31bf2368c25b8c2a830301ec1d48180850b1fe42fe80190c9e2e7c64a85570c6a1ffc7029465284e08146fc82a31add057627083471acd038e2338bd2803317ac04280190886063c32782850072131c3e38efd02c607540ae8f2f22da106c3b687710ece014490f80e2898f012c19142858032021401c923903860a14a3287f9081606fc26d8248837f182458e81bf174d0a160e1864f287e0a1222dcee302ca36341db845a849318243fc8248850b17f40c4803904da02b438380cd0dde42020bfc3a302fd09262058bdd037e33b200cc0852732193c0e980190072193c0f69465284e092414280ad0ff2083c63242498c122c7c2a684e68033021491c864f0032074a104c7f9100a334a00cc2490a9a18d401c86090c9e0064a32942704121bbc056854d098d08263fc8ced054632fa00cc2490a9a18d401c826d00323d5c31a882d240e4a6c3fc8208803300e413680ad0a9a182432784f9059a00642e5834c84db193c3fc84d48493193c0e986350a9600e40428189081e1f1c21b86090492230c0c6916d1e5e5034028876d0ece038c8af874e849300e428580850312103ca3287c7086e193c3d083b71b1a092428f838507e20c0c3fc8b6b174e0ff40f483af04d9142e3fc8b4889f349c41b244e7989a31043b08c4688e74ce448c4451961a02b45e6444f824a4d72226c3b5216d0c1e3fc8c3e856718d435d422189c23ce465e41a582a210ac11040a787660b1a042c0850bfa029c0d287f91a59069605380850c9e182418394650ff234d42a5803916b232cc1ef80ad0dde0bb45f481a5021645b479780d300a21a643b38451263a0aca183c0a705271fe405cc7ff1a81029e0538651010a0c1c2279465038602e41494307814e19442ea808513e6070c18382431299029e04285fd014d0f7e2a680ab037f04bc04381990bbe1774426884b11ba239c27d84730b01029e01c87f9010a06fc1ef8b9f19ce155c12382d3014e32540e18c2b27520a6c42588350dd2239c483938b1c02194c312875d0bba37e4364858087bf02143fc81bf045e0f7c22680ad09b71bbc263c1a51ead113601c82e1045e029c62681c317ba102c22693b287bf1fe411781bf0f8e00e404283df031a18b40e1916d1e5e5194a068d3700a21d743b386ab16d6190c32984510262241ca458602889b20bc0d288350dd206649c5862519d906fe3fc84b900721fe4042864f0312131c0df84d502f60cd422644d5866a33e2263c4d50ffe33e2239c6e908e512e63ff8e04896f01ec1d484030d95124e0d688c28047008c0a1401980321cea241c79d0f8111e61d4866c889f113c4f944738eba3802233c4e1196d0c1e183946510d5113ea328ae0889b070c61f44418ece0092205c889163a02bc5a443df963a05ec5a443c9874e3caa128c41704a103be17980ee80e74bfc039434b87fe1d9219dc34b06750e3e0c783c8871b1adc2b34385886a1a0a1a0c7cb0ad90c8e236928e802700e40094319897249f2163c2f529bd098e21e826280631a340184241873e090214dc40310a50a3e306865284ff15446f1422f8a9a09fa110c12d0f1d02167418085009611b2042d15d22da3cbc34c862d010a1f1c323818f0c9e1c1427286dd0c06172c2b085ad23f107fe3fc8d5883e71fe46e841a9825e35420d2c609105e20cc46c890b0e9504363fc8dc881df0b841768caa808708bc09f403f83fe010c01f813e817f00d41c64073a5b60d7a01cc64f010a01cc01c82f5081610dc22b824d04a2087c0e64039810a01cc17a840b06ca0214039864f034a03c40e680ef0c86147c17a840b086e115c12683b90eb202fc01c82b7254e1ad49a086650cde16fc3809245080100e6042803900e6102c21b864f039a48e428f824d0e3a088c0c440bf886e0bd4126840b06821cbc14780bf03520434a7481fc834b01cc32180850c9e147c17a840b086e115c12684fd058e1c7421b83b90eb244ec9a087b70b7d03de05080f71b9901ce03980cf0f52393c32780390b8a06949bd83810b96023406b87090ac21a9c263837c834b01cc06787a9053501ce042840b007201cc191937b0702172ca32864f011a1c242b08473034a0ee44118319007e04fc2e190c31f8e0884864407380e6172c04640738c9e0214227845508160c8c9bd80730b96193c3848561067901ce28f828104ea07cc3ed916d1d161004006807303990c8e04285fd05350afe41f884111ca24249af8652853700e40c44293987651944a642858ff22cd213fc54b173d094604e80c50f69088e3e3916d0c5a088a0f9c7c7050209d40f983188447005c354420d8dba1ae439041f3850a1f6a08ec3231d1d04363218531088101c617a824d081601c207bc6e9030902e62ea8c5504860c1a043c60d071d01363ff8d6c80730214205864f0072013412682f506ca3bec0e6407186821abc147404d8b9601341c08087098e193c01c80871c9e172c026937b00e21c242b0808d0b8a035c1c0837d0172) (q (ReplayFast.packedGroup 6 0x1dfc3028047184a2c4c31894470aae1d140fb4047809a021c461864d07121814749877f0796118c207843b0f92021400c864f288e031c0df929901c61dc474583b901121a6c348869d26e20d542e98047028222fc01b8e4726d639ea071c63101c6211c41a88ef120e194c91c820501ce055421486731e82359a073c55716e1031e00c80850c9e004c08980c719c20dac07393b0809b021c91c80871186511c0e788c30c9e006409089f3010e0214a23804d04fe0e8c0aa8249049d09fe3ff8da084f30e8c124425387a2021a127c7ff185109261ae84e083ef2ff40fb8c22845f05540a98c6a840b155c5a8418183022fbc0988c22830304b40978d66810f02143fc8087100a3722043c019010a1fe46ff80871b4612e41028c9503861fe404280191bfe021c6d181550c6230ac5cf8557051e06044844205a8ca37e42b2820502aa18c494d842b0566215c39687a51ade20642a2827f0efe4cb474583b90ee2168c2f485e70f8212149a382f908bd021e04287f9003237fc25c94651bf2021c797940d0eba35bc5cf81310aae1e32043c0850ff212e4a328df9003237fc318864f18561b240e68b9f0aae021c33e878d015235bc3ae82e319cd06064208180844351240c0415d96e202a466140218676094c01040e382ba038a042c805010907de0aa9216834f0eb41fa844a81d70eb419f4085803202e404280eb034e1d5c316841b1e5e179499684dd0eba152c3fc81f6834f006404282c50c9e0c8c05c94470ffe363c31886090a76145a085c7ff182503ae8ae80858172070c00c80b9034e03ac749877f0c9a0f2c30481bf0a96511c042822f0c62194c4828907121623bc41a88d9106609241108f41029605547238bcd08a2034c176810a84432ffc1108bd4849313ac2b88b0c845f00640d380eb017219340df9447010a152c0898bd706d6136a042c54b0796182404286310ca624144838909106a23944208f39049e13ac2268cc4810b182408983df19d205ec91c8084837f10e42d041198ff22c72075c019034e182408c94650a961fe4075840b037e18c43298839049103ae30480ea823300640d380b90872063c30480130c62152c3fc8653120a241c485883511ca20cca32822f021a0ee499687711d160a7c2f38279050210041aa8119028222fc0e080d30a0e2c741278ba6845f0a1426a41a78172070c05c84390c1200641178e930efe152c3ff82cb000e18c43298905120e23bc46c9447034e2c6c6028bdb044302b40aa86ef0acd069e30486310ca6242c4198907106a241444a8f3904422d1c664829f119201e40558155059a0ef41df81a685971ffc2a58e930efe182432781210c62194c485890910662104a2382cb089a0b9a0d3c1a706dd0b9e1738c04859718c43298905112a2c6c5bc852b02aa0ea4198866d16ad08be3048019074a18c42a68653121620cc3fc858905ce062205cc0b9118608bc05b8f2f0eba106c304801908ee31f42a586310ca6503426e890718b20b2c63d44778172230c11780b722da3cbc34c86e9083606343e48609003218d423b87050dc21b742a584b702a6194c3968905120e107c47788d90fd60fc43bf85a50bc613ec04c813f24ee388a25bc41b281a137493b8d531b960acc6c544778172230c37c822f918602e400c8477045e1ffc30486310a96194c484884109fa2cca23bc6090032152c3ff801b02a61cb4217842b07a248e468844678752215c44c866c88b71ffc64042c58ffe3752117c7ff194102e600c80b9118618b420d8f2f0eba0b1400d87f9045e1374996854b03ed08be11780190172006c797875d1a8e1824329890712162394419940d28ca182425b8467128e15ca162c0b9118600646a386090036152c16242cb91ca251a162cf2f0eba18b43fc82c508ee4cb40fbcdd103ee3562162c7f91e5e1d743298905120e481c47282c5281a11dc632894719390b168b68f2f0d321d747518f3d083e10bc069940d08ee1d9c16582f5049a0b12165cd35128e3422075c2cb01d60f7c089435d825a0d7205cc0191a8e02e42a686090ca6242c41981891eae09b205cc54d0c9e0c8c46181ed00320e940a98d470c12194c3968909085e10cc42080b905ea0cc40c484f908b515362a681888b131ffc61f43a58ff20e922c0c15502a6319a2bec1550f0a485a2b9cf5716d512de6bb84b7174d119e65f8467169115c60aa8f408adb05541d4867e8acf52e427d45618ebe251a171c411031e10fc1da830926ba4eb41a893eb27d20cec08282e28a5718c4329867d12122da42958d488aa304bc6bb453b8a9a194c298c9090a5721042264529882231fa27ec44d07a231ca275cb151e722d02273c15502a62c920bfc15502fd09d63bc8bf1026230b20dac4290369077613a81dc84c710443e487711d160e0437a8740849f061c2b29471033204bc131410d861210fc0c78401049e10449f5810c89ab2dac2ba8b1c87cb0f941eb835285c718542c7421187ea0b8c0f4886d079a0ca20f7cb3b1e722c3a0adc43f076a0c249f48411031e4fac082805302b605840a5926f00f605f4092935d069e1dd439881ef042231fa25bc54d0c123d5c233c2a319d9116e0e1807b089a31d46a581530db106d61d481b4889b05540c042e7815601ec43442858a9a182403d828517ee1ffc1518c3f28ca30ca142c0ab10d1) (ReplayFast.packedGroup 6 0x48e409b40e5817608f42098317003210dc1dc801101ca18ac0c680f106121e2c3b581e506a241b4a0440f1a4721fe40c480f11c1d048618b8019002203942fe85c502be062427187ff01e31fe42ab80391b65039691c81ec81770044461403988560912010c865057a1232008c011062e006405d83310c9e00e47bf802081770c5c00c80110886021c131804c8043110c0c7824d0822496c19882670f92193406886791d264f5c37e81f10f6615dc352851105290046008877b00420132036c121051d008618b8019252200442e28317003200841334011862e0064078801100da011a008c0110176070c18040bb862e00649488515062e006406384e3031204bc136807b068e212c4208d2902f9004600880e500db50340264011862e0064221829f0a2a0044908846c8023145418b801901ca0a3405d8443053e11b47238e93264a1ecc0f0801100d9039618b801908860a7c8ae40218c96063c1a084df1dfa03c4948877508120ee409c8021298603942a183e903c6503c299923f25c9039699480e5026e4b92010c4090886063c18488a909960d449d6802083c31dcc0f080d0851b0c24221818f082619140b7c78b03c905263dc83548247093412840e598064ca2036c8bf117605bc03688788177110c091827301ca02ec1bb41378cd219943d54019851a024c05c8019047a04dc0f6863105a2062209bc43b053e08f4026864f0a3e073409b814905f504de315843b264a167409b843b0b3104de04e81370aee0a463e486490a8103fe402845a8033006411e8006818f1ffc18340198522031c00c80b881370b4c97040198bfa00e400c842f0c6a0a6c0c480ff01b209b442c824705a62214156870d091a0d342a9809a8537145400c4291818e024c00c85150bfa07b213fc7f9189909163038244818f02e4049880504fe1794162940d0a2a303c063817b01ba333a13fc01904ce1454402939b07c21f242b58af70ffe107c3d48d8f08b609142ab8516817309fc05c87ff1a0d02e605c827f0ff2085c68440b98522112413f809301723402148c27f100a33f213fc28d01261ffc11e8791052617f43278d3902a607342fe8d3908760a7c1dc8b570aae09fc215829084ff1cb42eb827f29061dd4652813d0efe1f0474c835485230f44688428d81263a0a13fc60b0c0e34ca134c4bd0989047e1758bc88127024c08f8269010a3402134c093023e09a43fc8d0884d3024c08f8b4b051a193c32685c7066a341a08fc093023e021c28a8292823f0a340e18047023e0a320dec5a50ac63a5a08fc1c304d2047a090c8f72761024e0498805037a048413f8291008e4dec12742918242024c40281bd04fe1934023937b002618c432793750aae0cd45fa8d490a620a3a090c1bd0c9a024c402827f02422d7402385c7049f1ffc5b44121812620140de827f088e4e6c326864f008e0b8414685c702420a4412783351979093e3068631049e4ec441a89070e7a194a148c7ff17e90a360498805037a457413fc64f03861d5c5ae83351aad06f6049864f04fe06f4142d37b010d09fe049880503fe09fc20780870c5210e417d83c484ff024c135c64f037b06243fc83351b05056e3fc8bf68127024c0e181bd02b6011c134c64d088e0ee43a38f030f2e11643d984f527d24f84352830b071e4afa0dec15b0126047e2048447077252ba049c15b0c9e075432684470c9e1d5c26382391d26024c08f804c81271d5c17e804d0f66085413980930b9e0a443db8878823f09cc04e8149026e05a40de94c3153a174a049c64d09be063c3e4862b0c06104c223876907e2047c723809301a1047e08f87a7101215da0adc15b04d2021c28a864f04d6070c58e8335187d09ae3fa81c3060d09a6043826788da18a4133415b810e1fe428a818902b6004c134410f80fa154c08742698b5611b20adc6310c1a056c13693b1106a241c2ab865282b718c430682690aae194c4848841089a056c6d942698c9e0cd2133d32d08d909763ab81d484a7011c3ab8086849f091c14d423d8ee24cb47978629008d08e6a238322833b13dc2bb416782ce4f340ce4229884a08e2112c229044a089c11e8ff8844b463c112903a845347048098229230d05ae037816a849341ac10d8fa48427084c97a87d6842718dc2be420588064e1a0fbc613061220a41a881250eba1a120efc01500122a2a0e7c42107ee112c4578187025a0c1444588350336065c194832d0bb6099c12e831e837f221c9704159888a09a40ac805707aa06fc0f08213004906fe3b3928282b319bc38d877681ef22b42f08366807f106c316936d007d03ae22286fb0bce4e4c3f6871502b1039e203875f27ba246ca1240e385d636c206ec3810832398c2d0826b07ba037494584410fb503762f486f50d521f540ac875a8113105413240718c5e14fa00bc0291e661a64207861f0f8e10dc17a824d111e03dc200801703920ce40f18071062a00349e181de809b011c043808504a609fc91c80e30386013418e88571132054414686491e061dfc23c404d8ffe324a023c087010a006402380c701ba0f44071804d088e3a4c3bf88050c1a361c0aa80891a9e1dec1318dc1199a3d04770834681c720143ff8dc681bb201460540c7900a370a044c4e11096210413c80eb1b0d013606e8047810e021400c804d1186193474983890796))))) (q (q (q (ReplayFast.packedGroup 6 0x445c28b77073e2d9a043c0650929021629785b280ff004403f8011170a20045d740838c7a180a036c0110d01009e0088026809b004403f8b54808f004403f403f8ea215da01cc01117462e045d2802d174d00ae12681e0803f519460f4013826204b46194011900a004c00881ff100a48e400f80110026024c078401f8022004c12240118022007c01c937b010e007c06e8038803f00ac00f803f008e155c0e1802b007e013442688330026056c3fc8cbf01524ed2023c0130ff2319201fd2390bfa00e4015801f0026024c6208c5f0aae01b405b8bb68073007c009826b04f6034438f80928057007c0098b23007e1fe40498b6b02b200aa00fc01f00724dec04280868073007ca3280470c6a004c041808509263cbc8b6876d0ff2155c6bb8cbf0072181c043807b1a96003c3798653076e0414105890b12120e5c419884102964ed41e7817c810b48e4041c04700260d8c05c404d8026056c9d887f9197d011e00f80130ff22dac026808500261fe45b5804701ba2cda026c013003e1fe405b8b6a808f004c3fc8b6b161605ec10b8b60803f06b43278047003e0bd4126888f039a0944026401f802609ac01f85fd000e02e442d80d905b2216442b88851132007c1e880130105011e009826b010a004c1358047007e0b841d04085a47202e2041c7ff1a91011e00987ff197900fe009824e8057004c0428b608043164c2e9401f82ae007a009c013008e0084104828508d90086023801308da20143fc8b890aae008460a841b1e5e13743ae808303e500860238013100a1fe45c482ed0aae021c3068575015224340da884d01a600cc419810f10ca36fa009c04700260084015808726f6070c13f86350056004c023808726f60574a3281ab0aae0792015c0130042011c0e1802b1e5e1d74a3285570ff200fc64e808380f60ebc09881e3030500fe01585570c6a079401582ed0ff20c5c010801304b200fca32804702be01ec041820f0c460264153813e81070ebc0f4802b062e00840098259007e0a1c17d8299010500ae023801328ca048c098860700423cbc3ae828d075e22444558845128e044c33387f90b962e52010c0210026519420780470116021c015937b0c5206ac3ee875d0d42155c0f1408b802651940158021062e050c207831704b2022c0f483af05ca0804859402b825a04c40d84021802651942078047062e04642e180870aea4dec314884b02ba1f74446875d0519004e05f80470026070c0f64013808e0ebc05f8189010e18d4010826d002602740628153024a0fb4405842f0525008602383af031201ec04380bf0c56103418b825905ca07a407280c7026615142a9834d09be0304010862311f621940154021886e115c7f3802111f600aa099c317017e103402380870c56096407281e903120b9403d8003037a04cc31141bd862e011c043862b04b203940f483af031201ec0998fe6818f06b4023818900f60a4c17d80d91fca422c84b40bf808e031c2ba884b108204b402386a10311020e03d8fe7017e023404180631176130424b913721e6453c0a8838c8363011c3fc8c328357011c3fc8cec82bb011c2854123808e1aaa085c86f199903fe1cf828e80db18c403640e5a5c649fc0d5404781ca011c327825d01e3193c06581d081cb48e4402804701e2193c07284c7006618c4749877f288e063c026831701fe042c31587ff1b1e0a440aa84290ac6498408040f1900a4902072ce83008f48e407281b101ca3a4c3bf94470c9a070c0c785fd08921f2432780070c6205742ab8335008e06d46028123060a10a40aa83a3020209f444e80f111e606f20aec7ff1636099c5bc40e5918602dc1e880e50c9e0cd42ab85fd1186006c318864924723c0c3bf815d075e08820aecc5702ba31ca110c14f04863442072c8c301ca1ffc2fe8113016e18c459983af02a6013404e80c5024a0fb4405842f16ad039691c80e50ffe02dc2fe811316662d5c21781531d46215c32483d111323c0c5bc877f0201039691c8c9f0ffe17f4089822128ca0f440728b0516422cb458f817b054a2cac3ae823a81cb51942fe811301ca2c545848b0d0aca10bc0ab867a81cb03945a08387167103961298f89070e215441a821701c9094e5a6817b042e2dc2110c5fd02262ccc58d834916ad06c60d88252836b18c433e415d860a055411081b4803300640ae428f87ea1012146c3fd03d20ebc199416787fe02bc377816683ff07fc04342458022091213ed22b1e8109ee3ff8c6284cf1834133423987aa35e207fc7ff0c1a193c68c824504ce0d246c7823901fd042e402810a835306a413cc12d02623032133c15504f109163ff8d5683ff099c0ff41e1882e078211ec54f0ce9088e30994548423001413e41fb8c2215820f8c2f3096507be0c782ce810b13a404241e58c0e0a8a0f1c607057d07860c68222833f192418d415f83d235da0aec45117f904f61d5821080e70384039916a8273067c9e6820482472f9c0d88bde823f0b7c08f4121a7ea0fba078c7ff186103962758b96817707bc5bf401981560572008c0190c9e00440e940198176004418b80190c9e10dc16380e5009a09ec02340e5858e0bd409181cc817708f4026823d062e006405d923908d902ee3ff823d0176048418b8019086e0a7c1dc827301ca1dd4652813d195a0d5474c81fb0f82) (ReplayFast.packedGroup 6 0x80c79590fd03da0a5ca2b80810b9e04fa030c1d5039a511c0ad8145039a003c0868102801f0184045815d001e07540218d8c801f0734030808b02ba511c0ad815f0362003c3fd8200801f511c0ad871108620b5412387c5087e100c0c383b728ca07b40bd947103fe211c007887f11421e7c0f5408b839a0184a23824e80c301840818061041606c40af820101161084400815d044a038c10b81fe81ab107c21084290402010c14f4061839a01840ad844704a207fc28a815d1002080414f80d5008509460d8815f02f60942030c1b1039a057c3f9815d03aa10e428a8061053e05ec0214251a47208220edc61711ca20d4a38812f0aca0f0c0ed88a280a7014c089424ba44e0d2a117c317020507a612c82e503d24dbc8a04121824208bc6ce40838c3a137c041424982621a82102c259040a2cf40548c16843f1f1c0dac1b510021fec5d9410b809a042c0548c0a835306a413c8bea840b013459e41b5970e1fcc5c441638a9e01348274129a36646ec24e900e81db436c0ba911e819f105ca1e40af88aa3f02056c90301f5029e09781b480a7011c029404d815602b4026405380a6029c263405380a6040a053c05300db01b4081820080db53240e182010eae0942029c04b004e056c029851500d9014e12480af00a6082c10f80cf04120ea410183b90412056c3f9871102ba46241258e8b0ee21b54106848280a710e41d980a700a502be0ff8249087202bc1d9816300a73b8c0b2805306ae03b42f840af836209240ad820b0752070c0af8f39109a21ec3f9820502ba08240ad820b085a09240e1815f1e72211c20181870f8a0a640218129079a3ce4426887b015e100c377827103ce0b0a124c027044909066c88bfb03e22dba112c251040108863fd8ca883f31b8c28d41d9800634144418ff4820304041be81d9099106ae2db84b51cc1069e7e18fc7094a3f220b7d1b7237e13bc83e41578b6621ca090c22f02a2324208fc3b10752361a080c37d0202129c24c90288203407c25091c6809f0fe402740f78b92044a074c433194d01360d5804d176a03a45ee81c70ff62f3a074c1ab009a2ed40e38bcf01d206ac39a8bcd084201345da804b17ae0554749877f088e3c741328bcb07e6040444c88b1160e10841d38f4c809b06ac2e4804d160d01de31d8433200a06ca026cbd702a601345ee863b086606cc42b884100ee1fcc5ed407783563c7436f8bca809b01dc5e785fd009a2f5a03bc0770ff62f7203bc1ab0c7e4dd403b8bcd17ae4e645e4811f01822f2c78e80e990022f6a060c15101fe03dc12040b7875a04c432d4077835618fc9ba8bcd085618e46989207115a20045ed8f1d179611740d3877f016e047a026c1ab0c7e4dd45e686392536215c40c81571e061dfc90b85cd17a9010e023804d08aa010c03b80a1018203a41d4820b086e1024184816f06a1030608182f50086115403b840903f2048406041f987d21f1c3e68f4b2a060d42060c0c1008611541aa8771028b1fcc0ae412180ee028417a81b108aa010c16681211d1614543b8877b281a07fc066805126e206ec6cf815f015e0aa41c2930b049104860ae87f3018348e40ad407785ea06c437480770dda057420791588087115402382f500864bb484d925d26ee030411282bb03f238040ae87f324ee056a060c1b100ee1bb40ae840f0f29010e0218267004e05740a2815f03860bd40d886ed086e1fcc0ad8121273605b4105822101810516133802702ba0bd40d886ed00863cdc0f38437059a1fcc0ad932510be0aa40ff8dd3004a1a5c0a28099291e39920a2c519028a42ec9c982bb0449099e01382cd03ce102402182f5036245648b681ff0552057a021c0272472056c021806d8fe601b2021c02705ea06c49c080090016266c0f382cd0086057c154851503fd09762a78378813f157430e809f1dd1096e68b920b0cd506fe33294ea832718740594191885e03640df909c830b0614858911b02f23f7a0c2c18521aa05cc809418582ee05d47e540e9875e06f203bc8751e6607fc37781b08033064400c807701d102467368eae80ef0284374818d031e002403b81931c32061200cc2f5267e0ae417a825b086e00641ec83e704ba00249d684730f5a38ba00cc0910c020f640c685ef07ce49bc05086e904ba00242398e811e6e0a8428e887500f638dc70d83a90031097647d825c81230f640c683e70121096e15e82b905ea18040c685f7031e096c04681cd0abe395a12dd33f04b5064e03b819307d60f6405086e91ce9097674088d71c5d096e740925d1c5d094e1f48005069d094602387fb02b5093e3f9815a848b0444924423b8c72054c3924011802221f2030c01100c10886008878282070044081420b80222dda104c01116a908060088b8483ff00445cd41f38022365a0f6c011174507960088c9883c7004459841d1802236ea0dec01116cd06d60088d72836300445a241ab80222f620c4c0111839060e0088bf282bf004458c415d80222eba0adc011176105660088dee827f00445c841338806096a07ac3a702a2109416e80d901e9048e3bf80b68233203c0228742821f1a44238410588fa3e6c01d8fa681e31fcc64040e58fe63752068c7cb0f9a0092063c3b107522db2060c3a9223502fe1bd90a68127024c05b40b98c3e09da05bc445126d024e37293948117)) (q (ReplayFast.packedGroup 6 0x18422485cd0b922e340bf8032812f018439a80931002032c211804b169e11242e685c91bca00cc1d380f508a6025a056c0610e6a024c0258b4f089217243318033074e055406680dd05fa441c32c88bf254a0ad405640cd80c21cd40498f1d0cc60e9c2e6804b169e11249bd813f05fa050c28690c68197012c0658c4f088e018422488011d2634843cc879b038a09942e680330126007c1f981eb1a39032e0258449035a20040658d20809748e402587fb01d62e52045c5c9009d012e91c87fb0276012c3fd923900c232345ca81c5003e02a478e820f1ac9012e3fd808b019a3234222804a819b03ac3fd8b950116018431f84450fda1dfc02580fd1002336c78e93990e6a32d40668cd881fb2004030844505b62e4a066c0fd0125012e0308c4305b6012a045c0cd02721fec98f808b027720046f8408b80c210649bd93550ede022a09cc7fb24723372086c5cd00c1027e2ae809f0cc2096c78740cd838a018205cc0d9085e42740d7800702a204ea04bc1c5003d005e045801f1e3a14340a180171b6e35746438ddf005200b41ff86170eba379c0cd824b0866211c0498ca7240e363406682f50171005e00f8017012e072c9ee884b11ce211c90386131e6600a401686e90eba092c4a380931b1a0b3407b80cd191a348c1c18de2819b03dc06685c91911033650c85c91a3d025e78e87cf1a9a356c62d8cff005a359431d823d012d005e78e87cf021a353400b8189019a025c0468336821b007c30993dd1096239c05c9357002e1d744a38ea88173007c78e80b91e6600a4028876d031203349bb86d7036102e66da81671995022e00f8f1d038e14340a1808b1a9a36dc6da8b7d0c1e133c42588e7021a344c05c80cd0cb2058a05cc1c71e3a35349ab80b903de1d74181824b128e492c0498db9073a059483a410d838e2df478e8d4d099e212c473884d106602ac30781391d82332c06993570eba092c4a380931dc636e2045cf1d0286143400f87fb021a379c0278de31aca2e5430781f105e6165c0698ee30115043630f87350d0e48440498189019a0e9c82640b79ab64f746ef40af9e3a043203bcf1d0ff610cc05b807b015e36e46a68153075e01da057c07b011a3c74a32813d02b2006c6af814305e20ebc0578fbe82b33a8c0a9836c827b072428640b78ff610cc0898b7d1d4600a4a3288550eba2e3447281c90446007a04bcb931e3a2d7a027c159009e007c0e6804f003e025c9d08df1016e069c6df40979bd6013c00f8de7012e37c405b88011b7d02de027801f0392056204bc159038a3c746468d65016e0752027cdeb02b207b46f88f1d1aca04b41ff804f1bce51c4152884d10961d7443d888d00524d5c8a68dbf19ba1ba409e404f82b23c746b283ff025a51949ad832b1b7e337437482eb172a02a40cb8097009d07b66f58159080e20046df81c7191a054c5ca807b03da04bca3a947083e7024c0b683a91fa907b62e68de683d705541e441d5839236fa0e6c1c51919069e21283fb0f9e001c7519207115a3e643fb8b94817f36d405f8c76828b11ec44d81448307069c0c190db095643720c1c4a9094e439a053c3af0752350a008c011014e060a0dec1d7254906c60468f9f20a208d48244189840a23f20add16d1c0245340ea40eb82b6011c40081ad0ff637c407592391a41056e02382f308923c743fd815b1aca0fd41d6822902f71724019415b835a1124065c0cb039503d639a809308422e4c6458de501ea1e940918d20827f032c09f92391002348209fc1c501d71cd4049804b01ea20045c9404b9002322a00fc01f184203ac0c4801f18421cd4049813f183e00b4604804b177a3c745f680c104ae2f849cc8c1a81d704fc60f8189005a302417582df17a203ac5f0401f827e307c0c48f1d17da056c604801f0a1a2c440bd855910ad05ee0258bbd031212ec2e48c1a82b74d0c025c189038e302402587fb1841012e0c4813f183e071c6048b1105e63c745f6804b0e6a3a4c60d868f012504fe0ad813f18362004604818910421dfc0e38bbd162218e40a9817b1e7a215c40c92170b9a30620bdc0d924722f820afd1eb1b0104fe09f815b8fe6308209fc8010bfa302209dc7a90127057c6608b6f012636140f9813f1b3200b46cd81c718d204ec0ad94071a15056e0f9802d1b3631a431d840f0c3e1f1c0ad8f0f0b1a034c00c84850916021473885631b2a4bac256415b8e3a015a09dc1f3012636145b7815f1982056c5fd813f1b3218f479980290d32364438286170a9e05ec36e84e50dc2243468580d3086e04ea0afc0931b0a07cc09f8d99005a366c0e38c690c76056c5fd8b6f26f6364400b823d1a15056e0498d85039207ca09fc7f30126361409f8d0b03e6366c4108e17038e07cc410877f18d210bc3d285cd1b2504fe3f992391b35024e04988011b31024e0ad813f012631a45b780d90196085c120409383e63c746a28b6f038a2fec0498cc101ba056e3fd8d9a812704b41fa82e90152065c027884d078e4834045887b04de024c37481458eda453209fd2391a1504363fd8d4c81c70654286848f1ac5022e21084271b350186023813e80a70c2421a8268801f0754030800f039a057c11781bd0116056c105805306620824388821303da51940a2408b866208241dc84390416098c2fe821502ba044c20381550752) (q (ReplayFast.packedGroup 6 0x3fe05480fe820302a40e581e50c4202a463d83b104b20c0459687fb01ea3274049841b0e6a31741dd81e8815307940808b2d00f602a417881031936024c9bd8c5d191e0ffc12e4103965a01ec0f287f3193a208439a804b06b231b464b85d102aa037404687b31fb902a662380a919361fcc0818c9c81532cb40f2809318ba0404054820e82072cb417881e503921cd402585d1177e31b464b80d3015215b2080c1c9177d03fe07a8c7a81fb1b0c69240f59002326a077c49708dd03ae24b92c2800b12bc00240e38962001206ec6d100090366254800481ab152400240d38aaa0012066c4a70009032e2528004817f128c00240b98942001205bc49f000902be24e8004815b126c002409b8932001204cc4ab000901561848054812f1f2410f408987b6094a013c089004d024e78e802681170e9c0e7404b8b92012a03ec07d00090206042849480af015c002403f891602142c2803e80ff151c002407989e222da03bc01317ed01b60028183122e231a030c6b90a79015e09493a3201612848d84055876a3602029c0810009013e0b7907909da41ea021c4d902020012015c047001d009e013800e803f11ac002400f801e0f4401540178b5217742d3400f8056003c3bf8e9303a600ac2cd800f8056082c00b800f01aa012c0898155003e070c21d81e3053e18e40d984670085007e00f807e809717f42ad402b803e093c0ae401f801e503400bc10303a6040c036807e800b012c002804f1b7e005c6dc8e2b2735005e0258005009e36fc0e8873500a613a4002804b002e36f4015801f0126015405f8b7c80ab012c002804f1b7e024c749877f00aa012c002804f1b7e014c015801f002e36f42038e7f0156211c4268895106648e46898ec101a6391c0a5847880ab012c0028b7c80a700140258db5009600140e8861d0b3a00ac00f80171b7a1864203804f1b7e18fc3e4855d021a36dc09794711096239c02981fb031e111c6a682910e7e4c9422c89370aee1a7408d82c080a7001401581ca802f0434029804b000a0744015801680a7012c002804f042e36fa027c04b000a07442e68005009600ac00f8db716fa074402780af27ba212c4208248809f012c04b800580c2071c002804f00a60154a32802b0d590156029946500c2014c02780050056007c09e8079026602dc9bd8cd727ba32d2029c04f000a0184015801f00a617340714053800a00ac00f8f1700c24f742e68de4809f013c78e8060809f043402780530fe6013c08683b900c200ac00f800500a6399404c848f024a102478c8de7171a18fc410843b25321e5c8538f71053e377c66b81dd09ea1c4c2de86590a31014e00280610056007c5c98de528e204bc1a38199077a01e466d80991bc201546f888210bb21dfc36087a51bd21e8c0294055800a00ac00f947107820d1c66d83311e4e3482027c061000a00ac00f804f19163c642e68c8680a713d4774404f800a00ac00f804f18b61dec643812f068e310c9bd8c8500f22ca2027c0050056007c1ff84e1025a185c0cb8c8526f602b4621400580c2013c02981c718b6018478e800480a70184002861f265a0184002802d009e211c9038d65097617246af400580c2013c423920700aa1674045805700c2211c90380550b3a022c42588e7108200ac00f81c71916101c03b85cd01960ee403081c70172321c2b2802b003e04bc2048b29011a01ec04d817d0612132c0fb814b03be122400284c524aa014a065c061038e321c2b283b9081200ac00f80b91652023403d809b086a0c2426581f70912084205cc061038e081c049844d165102b60548b288137167496281f280ef00ac00f875d0eea01da02bc1c718b5015603085c9000d013e423920700c2015402b804f000e022e7c484bb0115013e03081c700ae0154645809b0fe6013a04dc06110960154644802b003e04b4420873501264b1459483a32975022e0498735009d015e02a884b11ce0184015801f0052071ca32875d00ae322403bc223190d015e030802d00ee013a02ac5c900c100ae03081c900962df40e8802b0c56063431e855d038a31dc02a8dbf0f9248e471582910ade344c07793df126e332c38685af0322006a02ac04b03a200ac0e28c770aba2df4315843300ae344c06c8a1910b2221402a870d0136332c062809d0b9a046493c4055838a137c2ae863d0c5614fc7358055129249e492985930e85015e02581d10056063402b80830f8e025a02bc04b03a200ac0e28c7700aa1c74015804b0fe636f420d805680ab17ec2b1863b09be157431e862b031a163429f84850b66034c00d8e7102a612b2015c061009607245be81c518ee02b40458dbf0056024c9d080af10e236da015c04b039236d45be81c518ee02b40458dbf086602e421e80cb1ce24c4c75180d3029600cc02a832f0e3a00aa02ac43d22da3cbc34c841b0f8e063402a824d0f0e41d40f040558e0a0c0402a40cb809607246da80ad10aa239402581c9011636fc797875d274202bc6db81310c1e4da40bd40b9809631dc6df863b0a9e090c689408b8096022a056c04b03922df46da854f038a31dc6de80ad1a261fcc06c8dbf017221644198506815b012c0e480ad247236fa056c1c90096025e3f98dbc811738ac39c404b80c2012c3fd808a8097018439a8093012e3c740568b5f00962d3c07f88b11082) (ReplayFast.packedGroup 6 0x6d2051c19701e101fe069807f004d022e926802a80430724015401d803a00840458702803b08b411b801c811708641188fee80bb3cdc727805d0086235c004927280bb0a748c8404b922e0024946404781363f6201cc155021900b60e48046802f15943ef400f801e173400b800f004e185c01c804b16e62d6c1ff8135038e066c0738b25108e2de4903802d16f612ec0518112809700e40078735004e185c0e3804b0f9e00a43ae80a3022601740458ba701d22d8a045c02f054a2daa02ec059054a2c8a025c00f0e6a022c02e804b01ed01765d387f31749012e02e87f3005d00e600780270812071c1dc809300721cd41b280a30226022c0258ba5005e2eca051c5c9001d012e21a84090fe61bac20382cd0612185c5d38f1910a225043e9875d26ba0d440f3848904220aa45a440398126003c0e3801716e62de45928f19108e1fcc4778b7b1042012c3bf811309ce18e490b4017801e173407f8039002e009c30b8059174e1fcc5d2942f012621549e98b628073003c0e3803880bb2dac0738bb28073065401c812f00b9022e59a87f3166501761ad800f075201740aa80f680bb0ee42bc80270116309c00f805c81171744007405da19a1bc48894039802e00e404581950af2050c36d800f004e00a42e88579028a007c86f872b0f72437201cc0270c2e00e402e408b8af2003c045861f271600a436e86990ece0d7c01286b90ba2051404686590085022e00b805d002e009c30b80398072092a02ecb2316d203d45b540398ebe2ccc12f8bb2802f009c30b80170072003c016805d0096044c00788210efe071c59184e1060a04b41d18155108e3bdc980889504360dc202ec00f038e2cca01cc0390096044c2158017001e009c30b8ca70b9a2d8a01cc04b022610ac11d80170096044c007802d070e2da200bc04b0226003c410877f005a1f8c2248027038e173400b8039166610ac3d24017801e0ee40e384090096044c410877f080e005c02c83a90689005e20387c302aa0c5c0c3842b0c723e2411d878f10aa216442b81250256049c41a893b01be234c44c88191cca5094051875d06a60c0c08a837502f2169400b856900ba1adc35888cd125203ac1c9934b00fe038a013c00f004e2cac0608b7f02022c4c0458b9f005a2e7439a804b16e2044c215823b0b9a2e5a045c08b16c2024c3f98b9c8183022c5b080930265022e0d28b9d011651945cb800f005a2e7c0138b2b03922c4c01780f681172dfc045802716562dfc0d28b9d0332003c39a804b16e2044c060814f02462d420d2c0271656003c3f98b9f0e6a012c5b881130c72069458981c503922dfa0cccb7f075a0662013c00f038e2dfc013808b8ff62e7a013c00f088e009c59f82db0265009e223808b16c2009c09941c5801e2c4c0ea81c5165507565898133001e1ce42228b5101830b7c060819981262d82099c8011739022e0998b1305d6003c045873516e103be0dd9336805f184c09785650c6e061c0a984330976329c3d2871910aa215c3c0883511ca210440c81990afe05f42d181db0d1a00bc05780ef102a1d8a0bdc91d02f5074e7248369102107463e4864d0c0507360e2802a814f0ec405341c3838607320d3c1a72069073e0e791a2839b07348e841a7834e474a0e7d001015e469a0e6d1df015e40ca0e1c1c3013602e481041c3a392033481541b39f9202dc7e241b1836606c406680cb202106ce8d9900f01b246f20d8d00b013246d20d7d129019a448206ec05301ba40c20d3c0af019a47820a4c7bf0291065e400822081e303c46414191815e4492084c61d02123ba43a181bf001212542c6415182a2478c81b80af23a9062606580d9206d060e8f680cd2075060606580d9206505be8df9013019a46da0a8c151239602e48114151819a054203cc3b107522fe2027c16f00f2013a082cc31025a035e6ba812f17e90046008847b0d3e13cc44d86a30302170c03e80d5206e40cc08280030fa202ac026832701ae2fd20bfd1df1b4a44aa008c659002105ee26284870999059e0c5870a82cb0c848744085810a18ba0b1c7bf1fa90576812809b205d05668eb91e5015e40e20a8d02d013640da094c399025104fe774802a826707140074021827a0082094c91d072d008609491490ffa3b6409f8fe5017e036404c91452286000c01090f122ce369429284610cca148c29385210a1e162c23d4021827e04a48a48fe50132000c06c9143017e45143fe8ed9026613fc28285b302e642cc32c8020826704a48a4813f1fca03648a190ab026504fe09491492176000c06580b7228649f48a24129827e3f9426b8129228a1efc8a081510006026c8a19309068642cc0ba90f082a304fc85d8fe4827f04a48a2813f000613440579143261242cc0bc87bf228104fe0949145017204f62e8802a827706840dd4129827204a400141398cb200aa094c58721e212fc3458128826705cc85941299fca03340b99143261242ca086cc750fe631ca084d4190cc1039608487fb01c9042670a88011bad040e2e685d126b104060e4800e81ff071c00740f58c761c9a054c1d71a2e042203dc08d01aa3e9a02cc0a918f601643fd8c9c80b30404623807b082e02a40f28c7b0c7e03fc02c892d18da0e2c62882ff05ae024c1dd407b8202311c59680a918f60bbc5df83f900f60974647937b01e9)))) (q (q (ReplayFast.packedGroup 6 0x840bd839707223b5c0a183e9061e0b243aa8126801702a400181090272045409e81230016010c3dc87b300520ac40ac8007004e011c01c80210045011e023911f03223f6a023c0470172033488e402780ae0b24013804902f2011a013c17701e5002e00580a90006042409c8115027a048c8f580270f721ecc5f2914726121a540a480290562010401082c9000e00bc0248039086a0c441cb8395016a02c483083e707d203c42874049a15a02e47dc4027827a048c8f580a9000604e4052800fa10a00840a192bf0812507a005c0a9000604e409e81230042002c00780a50086050c84291eb19d5003e054800b027a045448e8878801700840548139022a04f409187b30562002c48e862f122e00245f2801d10ce03ec0078027162a007c02d401d80122f940cb812d0096345c447820c80171ee401487b301e200840548003021204e408a813d024601840a182c9001601245f291470012021408592730039042e21b845707ae08e4a1b40858082252409f84df0a72223c96b40498286001c024815900ae021403e80f304563f3a079c59f02ea3f12042c143010a014c1158fba801700840a182af055605c492e800b0012012444780f300da225c2e140618f7200840848139027a048c204829f19d60f7421b869706a64eb40a086d7083a0182054c13d011900be06985c28007045409e8003021206f2001c021027204f408a81230212075c0b687ef086a04140b780430f72132c08a81390212041409e816d086a05bc02187b90052001c0a8805707a2008409181d70fde02a403f82ab048a000c00d810b0fa200ba054c109020a045409c813d0152223c480806f0b0e04d2098c5c301a60cf2054c115004202a40454105822a075c09e812317ca057203bc0130aa201da06bc0d7062e04c4082402f9aea2fd4631802f1b0502be86d8fc7015e438a01cc15300710296052811282bb04e407e40a5814a0b240b9817901724452081c59f016f3f7405b8fda814b044c05282c902ea3f7405b8fd881fb0454029806f0686048c0bf816b01fa47ac081903100060764119837f0149040e037834302061cf400d410380de048c0b580fd01e2226c081800d02cd044e0ae818121ca02e487340679f36044c078813500ce0104281848104c219a4261416b824601bc0b58185029e11f20c2c06f024605ac006818b0a7906060ae819b0132438a0b5c16b1a4905fe037812302fe045445f81808307140444d417f80de0454091930701e20104240866922c63e6c2818475022647ac0b6818f03a20424288813707d20f6c0bf87c08303065c23e416b91a219940968481001a062a056c1a5015901be94280430b7203f4037816b036e04b20b5c07f02d505fe17b83ba82d7014c02185b901fa40d4395903080df048c021916722c616e46928665123a283c03781d7124207f40b54147828e39240658e3c828f02640a3416b83b201fc04181d308ca051e0668f6080df06c4091804322ce458c2dc8d250cde19942438a0f00de03f40b6816b25ba1f04187806d0e6236bc0a38083086a05e417f807f206a1ccc800416f82d605b41878dae824f020c03f4101831206bc06c8099223d011e0238fd681f301fc16440bf817202fc89440b387b6020a026c04d00f50296807900d016e4042024c1cf0092026c0668ffe80933ff405c91a08057070c024802a810b05242e1401b8056006c09c81c30093048c8a38be5008204fa015c139003600ac8159033016e40ea015c02b013202e48f3402ba3da02fc8ef401b8272006c01581810305006e09c802b009203fc00d40499c9a03347c0401b822a245c48e8049010a02947db85871fbe40cc3df818502461ecc09d81bb072e3eac0e6801b01f2139a052c02b019a121435e817f08d2049a025c0f5020202ca015c049038a05bc02581010056137c07880f5014a16cc0d9416f9f163d9434a823e809704e402581c7038a47642c39123024f05dc3df816e8097232c093891d00960872093c1c7038a12446d281272156451c87581732259071e0e2902120761a540e3847b08fe00240938916838f1a547268049027e020c0208583090107160299021022a39343678049038a2474465821c838b06cc2c18082836704fc0418041090219a4332839b0aed06960d280b7019643620d2d0e5013643720aec1b31f8d03a6046815d027203a4817809923c905768f4808d207e02e409c91f082b305640ae80cd017247320cdc0bf016e3f1a089c11301ea3e6a04ad31310ae014c1d880948327437404c8fc2815b02b487341899fb63f5c0658fdc82cb40f40c49022810301ac04040ada1c602b486d411d8b2a04d2085c11d02c902ee08580ba8057064c0154103820600aa0ccd3550055020e041802a828b05140154119823200aa0cbc7430055065649e802a830f198c015414f8b1a00aa09ac66b005500a6014802a826737d4015412d9e1e00aa095d3570055049e2e0802a8247173401541158b9200aa089c61b00550436320802a8213071c01541018aba00aa07fc657005503de30f802a81eb187401540f18caa00aa058c02b0d8a187405881f9004903ae015858d1e1e172431740358056165401a8319249903a605b80bf2071027e01584df0aba187431e8109013e345ca0c81bf1039039e03e81b481bf06d405180c100fa054c7ed40c181a6) (q (ReplayFast.packedGroup 6 0x247400b87b3072e45cc3dc800b000a003c091852d003e043c01383e10c0615dc016812100760b2409d804f02ee2aea016c6e71dfa4bfa013c7b9003e04f408a8001002e1ecc31780050006484c06d8018803f04ac987815a80330064072400b802e001409e81150002247400183e90f921f1c1f185f50722002c29a81c100720392005c13d0272000400b8115123a002c2ff85f5000a003c09180710f820074083806b092a199439880370b2900760d8814702ee391200bc13d000204e42c380fc800b000409e81150246001400b9173122e03fc00f801d031a389c0dd80cd02720b2200fc1391d960334714401d802e04e409e8115000224743d9839722e60014001801f0592033400e8162803f000c08a8033002e04f400080f10272245c00a862f22e61ecc3dc8123002206ec0a681cd0346007c2bb86030a5a428c06f401f861a4d1c1a888bd01c1005e007813d002e04e409e8001022a019490581290732001448e801f222e032c88c401fa14604f409180270196440c898912f06c21f946d3801f1b45009e89482272201001609e811500022474007911321fe00141139120802f04e40804005827a04548b980531fad000609e800f000204e4002808d008d001601f8003022a00b40028027006200cc3d987b9001e048c0a98155009201640088017178a2ee41e887f7178d00c60138005007e1ecc000800f0246010402480310b1e050a013c003022a00cc0138031807e04f4001800f02721ecc046805702b205dc2cf801d204d009e0a98005005a00fc3d987b902720004007813d024608e40cc80310b1e050c0468026806304f408a812300620162002c02d007e1ee4001813d022a048c0e68f2f0066054c02c80050063007c0184005807e04e40e68123022a000c019815300b21ee479787b30002003c09e80050242324c308803c800b003c3d98115000600cc0248125039a048c0a980590aca1b3c09e860f0afe23a4469808d00090126024859f236205d486c4049a37205d48704027804e056201ec5650d9e0e5c11c803d0afe23a446980051092018c32f8132800b015c0ac81770b3e001201ec12502ea04cc89c8056805b00fc3d987b90d9e0004001813d022a048c01681cd1e5e00cc0a9858100b231e464082390aca007c307803d11d207ec2bf844f18b100f64698b2701aa01f4071402d80060454019813d001e000409c803f0f7200f402687b3000604540918155009200b407b87dd002201fc11c871701d90136007813d02ea023402b404982aa0434024858f087e0e5c0a181c100d2023403640498e2e36246c38d8f17f215943078748805b015c077802c807b00fc3d987b90002000c09e81230082054c2c08059177608e40978199007a3202020c003022a00ca01fc139001e02a4021403d82a601645dd8c790aca184478c801f011d00c60908c9307a21fdc64a402da1a2433404d90ce8023048c0498f2f028500060a5800f000604f408a8123027200040b6835b0022015c02187b90f6605440ac874d005a00ec0578179064a409c80e86b30af64d2c02c891f12561e243f281a71532056c00d80950fa2373a016c1390086075c0b687ef0346045c96a818b06120d4445e853c8023045400081d71175000609e808d000604540dc81b7039a04e40a5800f027a048c02b80430f72000409287ef007a050c45f82e300a605f441f883500fe3e9c1d880ba800304f400780430f6605643dc81510e9a015c0018011062e052404483e5005a05e401d8fb3203a4d2c48f8927104e497c018813d022a000445f87a7018e01e406480ab00f500063d981ad027a14a429b9275009a017414c8000807704f403f402d801e04f402b8003022a01b40b080af003b047c06a80c6802304f4007805700060454091801100da05840534011876206a2007c13d0246003c09c801d09e6451c613880f0226029400881cd0209008e05b8fd8804302fc893809922490076007813d003a00ec08e401d80420074011800f027204f409180a520ba0462011c00f0046041200ec00f0272008409e801d01fa029200ec02d027a00740918045257e334418580b302bd00b60078139004204f408a80ff024647ac0e68273082604142408055014a19a497281370342067a010c13d02462f9402080210dce0654075820d027d008e0db81348043048c09e8003001e4c245f2804103961c8c04e814f0e5204fa00cc1530145003e00e800f024604f400c800f022a048c09e88d101ea245c24a920b0ce2199409680b511c2122c39887c0803b000c622401980124c0c5f287c0801f0454091813d11a224740018487035600249ac800b188a06ca005c3e907c607d2001c13d022a048c09c8003021202a4005891d003a01248f588d1001e008400c80290f820d5401181ab02621b1c0049359005a3a6c0d9401991a203d498189110d3e482c0068731025a00fc00c8948809300740548003027204f40248100801f04f409191eb001d007600580a9000604e408a813d02461ecc31789170562007401081ba803b0084164801d00fd01260548003027204f4091802d0052024c3dc81b102ea05dc02480618592016e7e180cb1f9101260108142805b002c0548003021204e408a813d0246001c01184e7005a034c16481bb0072482c9bc4023827a0454005891d0152000c09c8123086a) (ReplayFast.packedGroup 5 0x15ec3fd80131aed000e002801f000e00640848001242204e408a813d0246009c07381b51c8a07340c780ff01e2000c08887071b4a125404081bb10ce070407d8fc707ba0f4c14082f70035000e08a813d024600849ac802702720004084921101ce39140e6818f01fe03c493c84df002e000c1458289002a3f1a00cc13d0002001c90881090181005600e801a800f048c09e8005003e00849ac80010f7e04e40118115004e04043db80f101fe001c012818d0056005405e81be802b063424a80bd002a13dc2bb8291003100ae088929d092a00542bb80190f924c148514027810e002c0884025800a04f400f812300424d6400381ca804704e400087bf027a03f2003c13900021edc3df813d022a0edc158806f000e023401c8100804304f408a891d0272048c006800910e6125490580f10cca19bc0df8111025a030c07a927909be046406791eb255e00840e582b71291008607a813d0246063c084848b07b6025c00e807d0036389200fc005015204e409e80010f7e010c0919359008a044c8a881830a2647ac3db80e90f7a0454078801f0042063c0849211003606d407288930ed2007403e82f101fa0f6c08189311ffd008609c813d00021efc02180450226048c8f587bd0f6e04540eb802100460ee41db82b1007209d2011c01b0032224c90940218042008a00fc00d019e0674929401b81ae20040d44005815200043db87bf027a00140748139022a048c021802b01fe006c00387370e7a47747be859f2252019c330401d822a048c3b482f6803704e409e80010f7e01fc06e4005827a023409e801b0e7a04f400d813900021ef43df8123000a012c00e807d0e6e473c8f787d10a11007639b9030801f05cc87380d921b5001609e801b022a04e400087bf02462344002800f03661cdc7be400f8506283c048400591a2391472181b2800707340ca809e800304e4000800f000604f408a80050f72012c00e801f042e3cbc10681950395007e0028001001e012c3488115027a007435c80d10dba1ba404587b30f72000c39480c309ea031405083130396020c0b486e7032a01ca00ec4df01e201c40a740058002003c001813d022a048c0028043036203f40808175003a05dc0308c45002f022c041813b023621ca005c065241600d4096400580020014032805f0269001609e865d001e000407a9278800303fc09c800b002e001409e81150002247400780a9036205dc03f84d28017005c002813d022a000400181230f721ecc8b9862f0d7a245c078800b214601c407084e5003e07340dd80f8803f007c012875b07aa066400c401f8d260062005c001027a045448b801501e2))) (q (ReplayFast.packedGroup 2 0xdca002c0010f7a000c797801102b604ac04981390f7e04f408a8123000a001c005802f0159002e043800b00a1001e003802f00b5001e03a80cd005e064a002c00100061ef400881390f7e04f40028075001e008c0804005800600043de8f2f0022061c049802902721efc09e81230152059480e8fc70352) (q (ReplayFast.packedGroup 1 0x43de87bf027a048c00187c701ee09540148093030e056c0088f2f07b200140a2800703521fec03b4007a6b20024006869b255e060c08980f102ae) (ReplayFast.packedGroup 0 0x272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35564 : (runProg 6 (evenMask 217) (s35564,get4 s35564 0) p35564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h76 h80 h84 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35564 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R u56 Z3279 56) 64),Z6821,(R u1 Z8 1)⟩,⟨Z936,Z4314,Z936,Z936⟩,⟨(R u29 Z1507 29),Z5132,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z5809,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z3538,Z7011,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1134,Z4527,Z1134,Z1134⟩,⟨Z1762,Z5266,Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z6118,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z365,Z3741,Z7324,Z365⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4731,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1956,Z5512,Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z6416,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4030 u72 72),Z7578,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1395,(R Z4852 u72 72),Z1395,Z1395⟩,⟨(R Z2159 u44 44),Z5646,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3011,Z6612,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z6843,(R u65 Z31 65)⟩,⟨(R u20 Z995 20),Z4370,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1554 29),Z5156,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z5960,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z255,Z3589,Z7096,Z255⟩,⟨Z1160,Z4567,Z1160,Z1160⟩,⟨Z1825,Z5301,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6182,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3843,Z7356,(R u65 Z452 65)⟩,⟨Z1321,(R Z4770 u72 72),Z1321,Z1321⟩,⟨(R u103 Z2004 103),Z5549,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2835 u120 120),Z6456,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z708 80),Z4138,Z7643,(R u80 Z708 80)⟩,⟨(R u20 Z1415 20),(R Z4883 u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2210 u44 44),Z5678,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3035 124),Z6718,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,Z6876,(R u65 Z68 65)⟩,⟨(R u20 Z1014 20),Z4426,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u93 Z1592 93),Z5209,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),Z5996,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z291,Z3639,Z7216,Z291⟩,⟨Z1190,Z4616,Z1190,Z1190⟩,⟨(R u108 Z1853 108),Z5444,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2612 113),Z6246,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3879,Z7501,(R Z507 u76 76)⟩,⟨Z1344,(R Z4806 u72 72),Z1344,Z1344⟩,⟨(R u103 Z2028 103),Z5586,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u56 Z2856 56),Z6502,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z776,Z4182,Z7718,Z776⟩,⟨(R u29 Z1470 29),Z5067,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2269 108),Z5718,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6753,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,Z6951,(R u65 Z116 65)⟩,⟨Z1107,Z4478,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5242,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z6046,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3691,Z7255,(R Z324 u39 39)⟩,⟨(R u56 Z1211 56),Z4676,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z1905 109),Z5475,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z6362,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z555,(R Z3998 u72 72),Z7535,Z555⟩,⟨Z1369,(R Z4829 u72 72),Z1369,Z1369⟩,⟨(R (R Z2082 u72 72) u120 120),Z5612,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2967 u60 60),Z6548,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4211,Z7772,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1491 93),Z5105,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z5759,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3209,Z6777,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z6827,(R u65 Z19 65)⟩,⟨Z979,Z4326,Z979,Z979⟩,⟨(R u93 Z1527 93),Z5138,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z5842,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3563,Z7042,(R (R Z191 u76 76) u84 84)⟩,⟨Z1140,Z4535,Z1140,Z1140⟩,⟨Z1789,Z5271,Z1789,Z1789⟩,⟨(R u49 Z2528 49),Z6136,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3760,Z7333,(R Z374 u16 16)⟩,⟨(R u93 Z1281 93),(R Z4754 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z5520,Z1963,Z1963⟩,⟨Z2785,Z6428,Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4043 u72 72),Z7584,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1402,(R Z4858 u72 72),Z1402,Z1402⟩,⟨Z2171,Z5656,Z2171,Z2171⟩,⟨(R Z3021 u60 60),Z6654,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3384,Z6850,(R u1 Z36 1)⟩,⟨(R u20 Z999 20),Z4379,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u29 Z1564 29),Z5163,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z5968,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z261,Z3595,Z7112,Z261⟩,⟨Z1170,Z4588,Z1170,Z1170⟩,⟨Z1834,Z5312,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6194,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z465,Z3849,Z7371,Z465⟩,⟨Z1328,(R Z4774 u72 72),Z1328,Z1328⟩,⟨(R u103 Z2011 103),Z5554,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 Z2844 56),Z6464,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u80 Z712 80),Z4144,Z7654,(R u80 Z712 80)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z4889 u72 72),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R Z2214 u44 44),Z5693,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3044,Z6725,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z87,Z3452,Z6903,Z87⟩,⟨(R u29 Z1057 29),Z4442,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1606,Z5216,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6008,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3647,Z7230,(R Z295 u72 72)⟩,⟨Z1198,Z4650,Z1198,Z1198⟩,⟨Z1857,Z5452,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6262,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3883,Z7506,(R Z511 u76 76)⟩,⟨Z1349,(R Z4812 u72 72),Z1349,Z1349⟩,⟨Z2043,Z5596,Z2043,Z2043⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6514,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4187,Z7736,(R u80 Z819 80)⟩,⟨(R u29 Z1475 29),Z5088,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5724,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6758,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,Z6959,(R u65 Z126 65)⟩,⟨Z1116,Z4487,Z1116,Z1116⟩,⟨Z1712,Z5248,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6056,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3712,Z7269,(R u103 Z342 103)⟩,⟨Z1215,Z4690,Z1215,Z1215⟩,⟨Z1924,Z5488,Z1924,Z1924⟩,⟨Z2734,Z6378,Z2734,Z2734⟩⟩,⟨⟨(R Z559 u76 76),(R Z4004 u72 72),Z7543,(R Z559 u76 76)⟩,⟨Z1380,(R Z4836 u72 72),Z1380,Z1380⟩,⟨(R u45 Z2095 45),Z5619,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2976 124),Z6558,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4226,Z7785,(R u20 Z894 20)⟩,⟨(R u93 Z1495 93),Z5114,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z5777,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3258 u128 128),Z6798,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,Z6833,(R u65 Z23 65)⟩,⟨(R Z985 u84 84),Z4336,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1531 93),Z5143,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z5855,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3569,Z7057,(R u65 Z221 65)⟩,⟨Z1144,Z4548,Z1144,Z1144⟩,⟨(R u103 Z1808 103),Z5279,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),Z6148,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z406,Z3765,Z7341,Z406⟩,⟨(R u93 Z1293 93),(R Z4758 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,Z5530,Z1968,Z1968⟩,⟨(R u56 Z2796 56),Z6436,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4048 u72 72),Z7625,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,(R Z4863 u72 72),Z1407,Z1407⟩,⟨(R u108 Z2176 108),Z5663,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3026 124),Z6664,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,Z6857,(R u1 Z44 1)⟩,⟨(R u20 Z1003 20),Z4399,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u29 Z1568 29),Z5176,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z5980,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z268,Z3616,Z7183,Z268⟩,⟨Z1175,Z4596,Z1175,Z1175⟩,⟨(R Z1844 u44 44),Z5426,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2587 49),Z6204,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3855,Z7386,(R u12 Z475 12)⟩,⟨Z1332,(R Z4779 u72 72),Z1332,Z1332⟩,⟨(R u103 Z2019 103),Z5567,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6476,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4155,Z7688,(R Z746 u16 16)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z4897 u72 72),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u108 Z2219 108),Z5701,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3082 124),Z6737,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,Z6911,(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z4462,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u80 Z1644 80),Z5228,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u64 Z2449 64),Z6016,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R Z299 u72 72),Z3654,Z7240,(R Z299 u72 72)⟩,⟨Z1203,Z4656,Z1203,Z1203⟩,⟨(R u108 Z1861 108),Z5459,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 (R u20 Z2647 20) 56),Z6286,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨(R u12 Z518 12),(R Z3979 u72 72),Z7514,(R u12 Z518 12)⟩,⟨Z1355,(R Z4817 u72 72),Z1355,Z1355⟩,⟨(R u56 Z2047 56),Z5601,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2927 113),Z6524,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4199,Z7743,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1483 29),Z5092,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5737,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u64 Z3169 64),Z6766,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,Z6974,(R u65 Z130 65)⟩,⟨Z1120,Z4494,Z1120,Z1120⟩,⟨Z1736,Z5253,Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6070,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3718,Z7308,(R u103 Z346 103)⟩,⟨(R u56 (R u20 Z1220 20) 56),Z4702,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z1940,Z5497,Z1940,Z1940⟩,⟨Z2754,Z6401,Z2754,Z2754⟩⟩,⟨⟨(R Z563 u76 76),(R Z4012 u72 72),Z7554,(R Z563 u76 76)⟩,⟨Z1384,(R Z4840 u72 72),Z1384,Z1384⟩,⟨(R u109 Z2121 109),Z5632,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2985 124),Z6582,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z927,Z4235,Z7806,Z927⟩,⟨(R u93 Z1499 93),Z5121,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z5788,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3263,Z6807,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,Z6837,(R u65 Z27 65)⟩,⟨(R u20 Z991 20),Z4352,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1535 93),Z5150,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z5875,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z247,Z3575,Z7087,Z247⟩,⟨Z1148,Z4553,Z1148,Z1148⟩,⟨Z1819,Z5293,Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z6158,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,Z7347,(R u65 Z440 65)⟩,⟨Z1309,(R Z4763 u72 72),Z1309,Z1309⟩,⟨Z1973,Z5540,Z1973,Z1973⟩,⟨(R u103 Z2830 103),Z6450,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z693 u16 16),Z4131,Z7638,(R Z693 u16 16)⟩,⟨Z1411,(R Z4870 u72 72),Z1411,Z1411⟩,⟨Z2182,Z5670,Z2182,Z2182⟩,⟨(R u124 Z3031 124),Z6682,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3403,Z6861,(R u65 Z64 65)⟩,⟨(R u20 Z1007 20),Z4414,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u93 Z1582 93),Z5182,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),Z5988,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z281,Z3632,Z7207,Z281⟩,⟨Z1180,Z4603,Z1180,Z1180⟩,⟨Z1848,Z5436,Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6222,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z495,Z3868,Z7492,Z495⟩,⟨Z1337,(R Z4801 u72 72),Z1337,Z1337⟩,⟨(R u103 Z2024 103),Z5575,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2852 56),Z6486,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u80 Z756 80),Z4164,Z7695,(R u80 Z756 80)⟩,⟨(R u124 Z1452 124),Z5061,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2224 108),Z5711,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6748,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,Z6946,(R u1 Z101 1)⟩,⟨Z1095,Z4468,Z1095,Z1095⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5236,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6024,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩⟩,⟨⟨Z308,Z3672,Z7248,Z308⟩,⟨(R u20 Z1207 20),Z4670,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1867,Z5467,Z1867,Z1867⟩,⟨(R u49 Z2682 49),Z6354,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z538,(R Z3990 u72 72),Z7523,Z538⟩,⟨Z1359,(R Z4825 u72 72),Z1359,Z1359⟩,⟨(R Z2052 u39 39),Z5607,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u113 Z2939 113),Z6536,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4206,Z7754,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),Z5097,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5745,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3205 u128 128),Z6770,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3530,Z6982,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1125,Z4508,Z1125,Z1125⟩,⟨Z1756,Z5259,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6082,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z357,Z3724,Z7318,Z357⟩,⟨(R (R Z1249 u84 84) u120 120),Z4706,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1947,Z5508,Z1947,Z1947⟩,⟨Z2777,Z6406,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z579 12),(R Z4023 u72 72),Z7570,(R u12 Z579 12)⟩,⟨Z1389,(R Z4847 u72 72),Z1389,Z1389⟩,⟨Z2136,Z5638,Z2136,Z2136⟩,⟨Z2990,Z6596,Z2990,Z2990⟩⟩,⟨⟨(R Z931 u84 84),Z4248,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1503 29),Z5127,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z5801,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6813,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3280 64),Z6823,(R u1 Z12 1)⟩,⟨(R u20 Z941 20),Z4316,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1508 29),Z5133,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z5810,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3539,Z7022,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1135,Z4530,Z1135,Z1135⟩,⟨Z1763,Z5267,Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z6122,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z366,Z3756,Z7326,Z366⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨Z1957,Z5515,Z1957,Z1957⟩,⟨(R Z2782 u120 120),Z6418,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4031 u72 72),Z7580,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1396,(R Z4853 u72 72),Z1396,Z1396⟩,⟨(R u108 Z2164 108),Z5652,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3016,Z6616,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,Z6845,(R u65 Z32 65)⟩,⟨(R u20 Z996 20),Z4374,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u29 Z1555 29),Z5158,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z5962,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z256,Z3591,Z7101,Z256⟩,⟨Z1164,Z4583,Z1164,Z1164⟩,⟨Z1828,Z5302,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6186,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z455,Z3845,Z7357,Z455⟩,⟨Z1322,(R Z4771 u72 72),Z1322,Z1322⟩,⟨(R u103 Z2008 103),Z5550,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u56 Z2841 56),Z6458,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 Z709 80),Z4139,Z7644,(R u80 Z709 80)⟩,⟨(R u12 Z1416 12),(R Z4884 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2211 u44 44),Z5679,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3037,Z6719,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3436,Z6889,(R u65 Z69 65)⟩,⟨(R u20 Z1015 20),Z4430,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u93 Z1593 93),Z5212,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5998,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z292,Z3642,Z7219,Z292⟩,⟨Z1193,Z4618,Z1193,Z1193⟩,⟨Z1854,Z5445,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z6250,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3880,Z7502,(R Z508 u76 76)⟩,⟨Z1345,(R Z4807 u72 72),Z1345,Z1345⟩,⟨(R u103 Z2029 103),Z5587,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6504,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4183,Z7725,(R u80 Z806 80)⟩,⟨(R u29 Z1472 29),Z5068,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2270 108),Z5719,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6754,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z6953,(R u65 Z117 65)⟩,⟨Z1108,Z4479,Z1108,Z1108⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5245,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6050,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3707,Z7257,(R Z325 u39 39)⟩,⟨(R u20 Z1212 20),Z4686,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z1906 109),Z5476,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z6366,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z556,(R Z3999 u72 72),Z7540,Z556⟩,⟨Z1370,(R Z4831 u72 72),Z1370,Z1370⟩,⟨Z2083,Z5615,Z2083,Z2083⟩,⟨(R Z2968 u60 60),Z6550,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4215,Z7773,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1492 93),Z5109,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z5760,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z6793,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z6829,(R u65 Z20 65)⟩,⟨Z980,Z4327,Z980,Z980⟩,⟨(R u93 Z1528 93),Z5139,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z5845,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3564,Z7054,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1141,Z4536,Z1141,Z1141⟩,⟨(R Z1791 u39 39),Z5275,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2529 49),Z6138,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3761,Z7335,(R Z377 u16 16)⟩,⟨(R u93 Z1286 93),(R Z4755 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1965,Z5522,Z1965,Z1965⟩,⟨(R Z2786 u120 120),Z6430,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4044 u72 72),Z7585,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1403,(R Z4859 u72 72),Z1403,Z1403⟩,⟨(R u108 Z2173 108),Z5657,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3022 u60 60),Z6656,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,Z6851,(R u1 Z40 1)⟩,⟨(R u20 Z1000 20),Z4383,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u29 Z1565 29),Z5164,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),Z5974,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z262,Z3613,Z7165,Z262⟩,⟨Z1171,Z4593,Z1171,Z1171⟩,⟨Z1837,Z5420,Z1837,Z1837⟩,⟨(R u49 Z2578 49),Z6198,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z470 12),Z3850,Z7372,(R u12 Z470 12)⟩,⟨Z1329,(R Z4775 u72 72),Z1329,Z1329⟩,⟨(R u103 Z2013 103),Z5557,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6470,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z722,Z4146,Z7661,Z722⟩,⟨(R u20 Z1424 20),(R Z4892 u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2215,Z5696,Z2215,Z2215⟩,⟨Z3051,Z6726,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z88,Z3454,Z6905,Z88⟩,⟨Z1065,Z4447,Z1065,Z1065⟩,⟨(R Z1627 u16 16),Z5217,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6010,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3649,Z7232,(R Z296 u72 72)⟩,⟨Z1200,Z4651,Z1200,Z1200⟩,⟨(R u108 Z1858 108),Z5454,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2617 113),Z6264,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,Z3885,Z7507,Z512⟩,⟨Z1350,(R Z4813 u72 72),Z1350,Z1350⟩,⟨(R u56 Z2044 56),Z5597,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2863 56),Z6516,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4188,Z7738,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1476 29),Z5089,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5732,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6759,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3508,Z6960,(R u65 Z127 65)⟩,⟨Z1117,Z4488,Z1117,Z1117⟩,⟨Z1723,Z5249,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6058,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z343,Z3713,Z7278,Z343⟩,⟨(R u56 Z1216 56),Z4691,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1931,Z5489,Z1931,Z1931⟩,⟨(R u56 Z2748 56),Z6382,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4006 u72 72),Z7544,(R Z560 u76 76)⟩,⟨Z1381,(R Z4837 u72 72),Z1381,Z1381⟩,⟨(R u109 Z2110 109),Z5620,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2979,Z6572,Z2979,Z2979⟩⟩,⟨⟨(R u20 Z898 20),Z4227,Z7789,(R u20 Z898 20)⟩,⟨(R u93 Z1496 93),Z5116,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z5778,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3259 u128 128),Z6800,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,Z6834,(R u65 Z24 65)⟩,⟨(R Z986 u84 84),Z4342,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1532 93),Z5146,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z5856,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3570,Z7063,(R u65 Z232 65)⟩,⟨Z1145,Z4550,Z1145,Z1145⟩,⟨(R u103 Z1809 103),Z5283,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),Z6150,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3767,Z7343,(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),(R Z4759 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1969,Z5532,Z1969,Z1969⟩,⟨(R u103 Z2827 103),Z6438,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4122,Z7633,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,(R Z4866 u72 72),Z1408,Z1408⟩,⟨(R u108 Z2177 108),Z5665,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3028 124),Z6668,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,Z6858,(R u1 Z45 1)⟩,⟨(R u20 Z1004 20),Z4400,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u29 Z1569 29),Z5177,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),Z5982,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z269,Z3617,Z7203,Z269⟩,⟨Z1177,Z4597,Z1177,Z1177⟩,⟨Z1845,Z5430,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z6210,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z476,Z3856,Z7390,Z476⟩,⟨Z1333,(R Z4782 u72 72),Z1333,Z1333⟩,⟨(R u103 Z2021 103),Z5570,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6478,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4156,Z7689,(R Z747 u16 16)⟩,⟨Z1440,(R Z4903 u72 72),Z1440,Z1440⟩,⟨(R u108 Z2220 108),Z5707,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6740,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,Z6920,(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z4464,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u80 Z1646 80),Z5229,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6018,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z300,Z3656,Z7242,Z300⟩,⟨Z1204,Z4666,Z1204,Z1204⟩,⟨(R u108 Z1862 108),Z5463,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u124 Z2662 124),Z6350,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u12 Z519 12),(R Z3980 u72 72),Z7516,(R u12 Z519 12)⟩,⟨Z1356,(R Z4820 u72 72),Z1356,Z1356⟩,⟨Z2048,Z5602,Z2048,Z2048⟩,⟨(R u113 Z2928 113),Z6526,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4200,Z7744,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1484 93),Z5093,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5738,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3183,Z6767,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z139,Z3521,Z6976,Z139⟩,⟨Z1121,Z4496,Z1121,Z1121⟩,⟨Z1737,Z5256,Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z6072,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3719,Z7309,(R Z347 u72 72)⟩,⟨(R u56 Z1221 56),Z4703,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1943,Z5498,Z1943,Z1943⟩,⟨Z2768,Z6402,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z567 12),(R Z4015 u72 72),Z7559,(R u12 Z567 12)⟩,⟨Z1385,(R Z4842 u72 72),Z1385,Z1385⟩,⟨(R u109 Z2122 109),Z5633,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),Z6584,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z928,Z4236,Z7810,Z928⟩,⟨Z1500,Z5122,Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z5796,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6808,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3335,Z6839,(R u65 Z28 65)⟩,⟨(R u20 Z992 20),Z4362,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1536 93),Z5151,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z5954,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z249,Z3577,Z7089,Z249⟩,⟨Z1154,Z4554,Z1154,Z1154⟩,⟨Z1821,Z5296,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6170,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3829,Z7348,(R u65 Z441 65)⟩,⟨Z1310,(R Z4766 u72 72),Z1310,Z1310⟩,⟨Z1974,Z5542,Z1974,Z1974⟩,⟨Z2831,Z6451,Z2831,Z2831⟩⟩,⟨⟨(R Z694 u16 16),Z4132,Z7639,(R Z694 u16 16)⟩,⟨Z1412,(R Z4871 u72 72),Z1412,Z1412⟩,⟨Z2187,Z5671,Z2187,Z2187⟩,⟨(R u124 Z3032 124),Z6684,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,Z6869,(R u65 Z65 65)⟩,⟨(R u20 Z1008 20),Z4415,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u93 Z1583 93),Z5185,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),Z5990,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z282,Z3633,Z7209,Z282⟩,⟨Z1181,Z4604,Z1181,Z1181⟩,⟨(R u108 Z1849 108),Z5438,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2603 113),Z6224,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,Z3874,Z7493,Z502⟩,⟨Z1341,(R Z4802 u72 72),Z1341,Z1341⟩,⟨(R u103 Z2025 103),Z5576,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 Z2853 56),Z6488,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u80 Z757 80),Z4167,Z7697,(R u80 Z757 80)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5062,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u108 Z2225 108),Z5712,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3093 124),Z6750,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3465,Z6947,(R u1 Z103 1)⟩,⟨Z1096,Z4470,Z1096,Z1096⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5237,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6030,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z314,Z3674,Z7249,Z314⟩,⟨(R u56 (R u20 Z1208 20) 56),Z4671,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z1871,Z5471,Z1871,Z1871⟩,⟨(R u49 Z2687 49),Z6356,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z550,(R Z3992 u72 72),Z7525,Z550⟩,⟨Z1360,(R Z4826 u72 72),Z1360,Z1360⟩,⟨(R u103 Z2057 103),Z5608,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2942,Z6538,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4207,Z7761,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1488 93),Z5100,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2300 45),Z5746,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3206 u128 128),Z6771,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3531,Z6984,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1131,Z4510,Z1131,Z1131⟩,⟨Z1759,Z5261,Z1759,Z1759⟩,⟨(R u113 Z2517 113),Z6086,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z359,Z3733,Z7320,Z359⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4707,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1948,Z5509,Z1948,Z1948⟩,⟨Z2778,Z6408,Z2778,Z2778⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4024 u72 72),Z7572,(R (R u12 Z586 12) u16 16)⟩,⟨Z1390,(R Z4848 u72 72),Z1390,Z1390⟩,⟨Z2156,Z5641,Z2156,Z2156⟩,⟨Z2991,Z6606,Z2991,Z2991⟩⟩,⟨⟨(R Z932 u84 84),Z4250,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1504 29),Z5128,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z5802,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6818,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R u64 (R u56 Z3284 56) 64),Z6824,(R u1 Z14 1)⟩,⟨(R u20 Z944 20),Z4318,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u29 Z1509 29),Z5136,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z5816,Z2329,Z2329⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3540,Z7029,(R (R Z189 u72 72) u76 76)⟩,⟨Z1137,Z4531,Z1137,Z1137⟩,⟨Z1765,Z5268,Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z6124,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z369,Z3758,Z7330,Z369⟩,⟨(R u29 Z1255 29),(R Z4751 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,Z5516,Z1961,Z1961⟩,⟨(R Z2783 u120 120),Z6420,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z618,(R Z4032 u72 72),Z7582,Z618⟩,⟨Z1400,(R Z4854 u72 72),Z1400,Z1400⟩,⟨(R u108 Z2165 108),Z5653,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3018,Z6620,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z6846,(R u65 Z34 65)⟩,⟨(R u20 Z997 20),Z4376,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u29 Z1556 29),Z5159,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z5964,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z258,Z3593,Z7107,Z258⟩,⟨Z1167,Z4584,Z1167,Z1167⟩,⟨Z1830,Z5305,Z1830,Z1830⟩,⟨Z2574,Z6190,Z2574,Z2574⟩⟩,⟨⟨Z459,Z3847,Z7362,Z459⟩,⟨Z1323,(R Z4772 u72 72),Z1323,Z1323⟩,⟨(R u103 Z2009 103),Z5552,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6460,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u80 Z710 80),Z4142,Z7646,(R u80 Z710 80)⟩,⟨(R u20 Z1418 20),(R Z4887 u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2212 u44 44),Z5688,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3038,Z6720,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,Z6890,(R u65 Z70 65)⟩,⟨Z1042,Z4431,Z1042,Z1042⟩,⟨(R u93 Z1594 93),Z5213,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),Z6000,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z293,Z3644,Z7224,Z293⟩,⟨Z1195,Z4619,Z1195,Z1195⟩,⟨(R u108 Z1855 108),Z5447,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2614 113),Z6258,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3881,Z7503,(R Z509 u76 76)⟩,⟨Z1347,(R Z4808 u72 72),Z1347,Z1347⟩,⟨Z2030,Z5588,Z2030,Z2030⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6510,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4184,Z7733,(R u80 Z807 80)⟩,⟨(R u29 Z1473 29),Z5071,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5720,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6755,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,Z6954,(R u65 Z118 65)⟩,⟨Z1111,Z4480,Z1111,Z1111⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5246,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6054,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z340,Z3708,Z7259,Z340⟩,⟨(R u20 Z1213 20),Z4687,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5479,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2720 113),Z6370,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z557,(R Z4002 u72 72),Z7541,Z557⟩,⟨Z1374,(R Z4832 u72 72),Z1374,Z1374⟩,⟨(R u45 Z2084 45),Z5616,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),Z6552,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4218,Z7774,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),Z5110,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z5772,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3216 64),Z6794,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z6830,(R u65 Z21 65)⟩,⟨(R Z983 u84 84),Z4333,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1529 93),Z5141,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z5846,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3566,Z7055,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1142,Z4546,Z1142,Z1142⟩,⟨(R u103 Z1796 103),Z5276,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2530 49),Z6140,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3763,Z7337,(R Z378 u16 16)⟩,⟨(R u93 Z1287 93),(R Z4756 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,Z5526,Z1966,Z1966⟩,⟨Z2787,Z6432,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4046 u72 72),Z7606,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1404,(R Z4861 u72 72),Z1404,Z1404⟩,⟨(R u108 Z2174 108),Z5658,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3023 u60 60),Z6658,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,Z6853,(R u1 Z41 1)⟩,⟨(R u20 Z1001 20),Z4386,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u29 Z1566 29),Z5172,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),Z5976,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z263,Z3614,Z7179,Z263⟩,⟨Z1172,Z4594,Z1172,Z1172⟩,⟨(R Z1840 u44 44),Z5422,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2579 49),Z6200,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3852,Z7383,(R u12 Z471 12)⟩,⟨Z1330,(R Z4777 u72 72),Z1330,Z1330⟩,⟨(R u103 Z2015 103),Z5558,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2846 56),Z6472,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z724,Z4147,Z7674,Z724⟩,⟨(R u12 Z1425 12),(R Z4893 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 Z2217 108),Z5697,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3080 124),Z6735,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,Z6906,(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z4450,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u80 Z1638 80),Z5221,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2424 109),Z6012,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3651,Z7238,(R Z297 u72 72)⟩,⟨Z1201,Z4652,Z1201,Z1201⟩,⟨(R u108 Z1859 108),Z5455,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2626,Z6270,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z513 12),Z3887,Z7512,(R u12 Z513 12)⟩,⟨Z1353,(R Z4814 u72 72),Z1353,Z1353⟩,⟨Z2045,Z5598,Z2045,Z2045⟩,⟨(R u49 Z2895 49),Z6518,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4194,Z7739,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1477 29),Z5090,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5733,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6761,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3509,Z6966,(R u65 Z128 65)⟩,⟨Z1118,Z4490,Z1118,Z1118⟩,⟨Z1733,Z5251,Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z6062,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3715,Z7285,(R u103 Z344 103)⟩,⟨(R u56 Z1217 56),Z4692,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1936,Z5493,Z1936,Z1936⟩,⟨(R u56 Z2749 56),Z6386,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4010 u72 72),Z7552,(R Z561 u76 76)⟩,⟨Z1382,(R Z4838 u72 72),Z1382,Z1382⟩,⟨(R u109 Z2115 109),Z5623,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2983 124),Z6578,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z908,Z4231,Z7803,Z908⟩,⟨(R u93 Z1497 93),Z5117,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z5781,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3260 u128 128),Z6801,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,Z6835,(R u65 Z25 65)⟩,⟨Z988,Z4347,Z988,Z988⟩,⟨(R u93 Z1533 93),Z5147,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z5862,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3572,Z7082,(R u65 Z233 65)⟩,⟨Z1146,Z4551,Z1146,Z1146⟩,⟨Z1815,Z5284,Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z6154,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z429,Z3773,Z7344,Z429⟩,⟨Z1304,(R Z4761 u72 72),Z1304,Z1304⟩,⟨Z1971,Z5536,Z1971,Z1971⟩,⟨Z2828,Z6440,Z2828,Z2828⟩⟩,⟨⟨Z671,Z4123,Z7635,Z671⟩,⟨Z1409,(R Z4867 u72 72),Z1409,Z1409⟩,⟨(R u108 Z2178 108),Z5666,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3029 124),Z6676,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3397,Z6859,(R u65 Z62 65)⟩,⟨(R u20 Z1005 20),Z4402,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u93 Z1580 93),Z5178,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z5984,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z270,Z3618,Z7204,Z270⟩,⟨Z1178,Z4599,Z1178,Z1178⟩,⟨(R u108 Z1846 108),Z5433,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2590 49),Z6212,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,Z3861,Z7489,Z478⟩,⟨Z1335,(R Z4783 u72 72),Z1335,Z1335⟩,⟨(R u103 Z2022 103),Z5571,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2850 56),Z6480,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z748 u16 16),Z4162,Z7691,(R Z748 u16 16)⟩,⟨(R u124 Z1443 124),Z5058,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2222 108),Z5708,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3087 124),Z6742,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,Z6921,(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z4466,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u80 Z1649 80),Z5230,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6020,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩⟩,⟨⟨Z303,Z3660,Z7243,Z303⟩,⟨(R u56 Z1205 56),Z4667,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1863,Z5464,Z1863,Z1863⟩,⟨(R u124 Z2668 124),Z6352,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u12 Z522 12),(R Z3983 u72 72),Z7518,(R u12 Z522 12)⟩,⟨Z1357,(R Z4821 u72 72),Z1357,Z1357⟩,⟨(R u56 Z2049 56),Z5603,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2933 113),Z6528,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4202,Z7745,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1485 93),Z5095,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z5741,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3201,Z6768,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3527,Z6977,Z141⟩,⟨Z1122,Z4506,Z1122,Z1122⟩,⟨Z1751,Z5257,Z1751,Z1751⟩,⟨(R u113 Z2514 113),Z6078,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z354,Z3721,Z7312,Z354⟩,⟨Z1229,Z4704,Z1229,Z1229⟩,⟨Z1945,Z5501,Z1945,Z1945⟩,⟨Z2769,Z6404,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z568 12),(R Z4016 u72 72),Z7567,(R u12 Z568 12)⟩,⟨Z1386,(R Z4843 u72 72),Z1386,Z1386⟩,⟨(R u109 Z2128 109),Z5636,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2988 124),Z6588,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z929,Z4246,Z7835,Z929⟩,⟨(R u29 Z1501 29),Z5125,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z5797,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3267 64),Z6810,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3337,Z6840,(R u65 Z29 65)⟩,⟨(R u20 Z993 20),Z4366,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1552,Z5152,Z1552,Z1552⟩,⟨(R u109 Z2357 109),Z5956,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z250,Z3578,Z7091,Z250⟩,⟨Z1155,Z4556,Z1155,Z1155⟩,⟨Z1822,Z5297,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6171,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,Z7353,(R u65 Z446 65)⟩,⟨Z1315,(R Z4767 u72 72),Z1315,Z1315⟩,⟨Z1975,Z5544,Z1975,Z1975⟩,⟨(R u103 Z2832 103),Z6452,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z695 u16 16),Z4134,Z7640,(R Z695 u16 16)⟩,⟨Z1413,(R Z4874 u72 72),Z1413,Z1413⟩,⟨Z2189,Z5674,Z2189,Z2189⟩,⟨(R u124 Z3033 124),Z6713,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,Z6871,(R u65 Z66 65)⟩,⟨(R u20 Z1009 20),Z4418,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u93 Z1590 93),Z5186,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5992,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z283,Z3635,Z7212,Z283⟩,⟨Z1184,Z4614,Z1184,Z1184⟩,⟨Z1851,Z5441,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6238,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z504,Z3875,Z7495,Z504⟩,⟨Z1342,(R Z4803 u72 72),Z1342,Z1342⟩,⟨(R u103 Z2026 103),Z5579,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6494,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4168,Z7706,(R u80 Z758 80)⟩,⟨(R u29 Z1468 29),Z5063,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,Z5715,Z2235,Z2235⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6751,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,Z6948,(R u1 Z104 1)⟩,⟨Z1101,Z4471,Z1101,Z1101⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5240,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6034,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3675,Z7251,(R Z322 u39 39)⟩,⟨Z1209,Z4672,Z1209,Z1209⟩,⟨(R Z1894 u39 39),Z5472,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2708 113),Z6358,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z551,(R Z3994 u72 72),Z7531,Z551⟩,⟨Z1362,(R Z4827 u72 72),Z1362,Z1362⟩,⟨(R u103 Z2058 103),Z5610,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2946,Z6540,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4208,Z7770,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1489 93),Z5101,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z5752,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3207 u128 128),Z6773,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3533,Z6987,(R u12 Z159 12)⟩,⟨Z1132,Z4519,Z1132,Z1132⟩,⟨Z1760,Z5262,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z6090,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z360,Z3735,Z7321,Z360⟩,⟨(R (R Z1251 u72 72) u120 120),Z4708,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1950,Z5510,Z1950,Z1950⟩,⟨Z2779,Z6410,Z2779,Z2779⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4027 u72 72),Z7573,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1391,(R Z4849 u72 72),Z1391,Z1391⟩,⟨(R Z2157 u44 44),Z5642,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2997,Z6608,Z2997,Z2997⟩⟩,⟨⟨(R Z933 u84 84),Z4251,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1505 29),Z5129,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z5805,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3274 64),Z6819,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R Z3287 u60 60) 64),Z6825,(R u1 Z18 1)⟩,⟨Z962,Z4322,Z962,Z962⟩,⟨(R u29 Z1510 29),Z5137,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z5841,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3542,Z7041,(R (R Z190 u72 72) u84 84)⟩,⟨Z1138,Z4534,Z1138,Z1138⟩,⟨(R Z1788 u39 39),Z5270,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2527 49),Z6126,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z372,Z3759,Z7332,Z372⟩,⟨(R u29 Z1261 29),(R Z4753 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1962,Z5519,Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z6426,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4042 u72 72),Z7583,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1401,(R Z4857 u72 72),Z1401,Z1401⟩,⟨(R u108 Z2166 108),Z5654,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3020 u60 60),Z6624,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3382,Z6848,Z35⟩,⟨(R u20 Z998 20),Z4378,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u29 Z1557 29),Z5160,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),Z5966,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z259,Z3594,Z7110,Z259⟩,⟨Z1169,Z4587,Z1169,Z1169⟩,⟨Z1831,Z5306,Z1831,Z1831⟩,⟨Z2575,Z6192,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z460 12),Z3848,Z7364,(R u12 Z460 12)⟩,⟨Z1327,(R Z4773 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2010 103),Z5553,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2843 56),Z6462,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u80 Z711 80),Z4143,Z7652,(R u80 Z711 80)⟩,⟨(R u12 Z1419 12),(R Z4888 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2213 u44 44),Z5692,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3043,Z6723,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,Z6893,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4434,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u93 Z1595 93),Z5215,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),Z6006,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3645,Z7227,(R Z294 u72 72)⟩,⟨Z1196,Z4620,Z1196,Z1196⟩,⟨Z1856,Z5449,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6260,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z510,Z3882,Z7504,Z510⟩,⟨Z1348,(R Z4811 u72 72),Z1348,Z1348⟩,⟨(R u56 Z2042 56),Z5593,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2859 56),Z6512,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u80 Z813 80),Z4186,Z7735,(R u80 Z813 80)⟩,⟨(R u29 Z1474 29),Z5072,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2273 108),Z5723,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6756,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,Z6955,(R u65 Z125 65)⟩,⟨Z1114,Z4486,Z1114,Z1114⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5247,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6055,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3710,Z7266,(R u103 Z341 103)⟩,⟨(R u56 (R u20 Z1214 20) 56),Z4688,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5480,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,Z6372,Z2731,Z2731⟩⟩,⟨⟨Z558,(R Z4003 u72 72),Z7542,Z558⟩,⟨Z1375,(R Z4833 u72 72),Z1375,Z1375⟩,⟨(R u45 Z2090 45),Z5618,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2973 124),Z6556,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z883,Z4219,Z7782,Z883⟩,⟨(R u93 Z1494 93),Z5113,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z5773,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,Z6795,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,Z6831,(R u65 Z22 65)⟩,⟨(R Z984 u84 84),Z4334,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1530 93),Z5142,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z5852,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3568,Z7056,(R u1 Z195 1)⟩,⟨Z1143,Z4547,Z1143,Z1143⟩,⟨(R u103 Z1797 103),Z5278,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),Z6146,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3764,Z7338,(R Z379 u16 16)⟩,⟨(R u93 Z1292 93),(R Z4757 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,Z5527,Z1967,Z1967⟩,⟨(R u56 Z2791 56),Z6434,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4047 u72 72),Z7618,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,(R Z4862 u72 72),Z1406,Z1406⟩,⟨(R u108 Z2175 108),Z5661,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3024 u60 60),Z6660,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3393,Z6854,(R u1 Z42 1)⟩,⟨(R u20 Z1002 20),Z4394,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u29 Z1567 29),Z5173,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z5978,Z2382,Z2382⟩⟩,⟨⟨Z267,Z3615,Z7180,Z267⟩,⟨Z1173,Z4595,Z1173,Z1173⟩,⟨(R Z1842 u44 44),Z5425,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2586 49),Z6202,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3854,Z7384,(R u12 Z472 12)⟩,⟨Z1331,(R Z4778 u72 72),Z1331,Z1331⟩,⟨(R u103 Z2016 103),Z5566,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2847 56),Z6474,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z745 u16 16),Z4151,Z7680,(R Z745 u16 16)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z4896 u72 72),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u108 Z2218 108),Z5700,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6736,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,Z6909,(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z4452,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u80 Z1640 80),Z5225,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2435,Z6014,Z2435,Z2435⟩⟩,⟨⟨Z298,Z3652,Z7239,Z298⟩,⟨(R u20 Z1202 20),Z4655,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1860,Z5458,Z1860,Z1860⟩,⟨Z2628,Z6272,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z517 12),(R Z3978 u72 72),Z7513,(R u12 Z517 12)⟩,⟨Z1354,(R Z4816 u72 72),Z1354,Z1354⟩,⟨(R u56 Z2046 56),Z5599,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2921 113),Z6522,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4198,Z7742,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1478 29),Z5091,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5736,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3158,Z6765,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,Z6971,(R u65 Z129 65)⟩,⟨Z1119,Z4491,Z1119,Z1119⟩,⟨Z1735,Z5252,Z1735,Z1735⟩,⟨(R u113 Z2511 113),Z6068,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3716,Z7307,(R u103 Z345 103)⟩,⟨(R u20 Z1218 20),Z4701,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1937,Z5494,Z1937,Z1937⟩,⟨(R u56 Z2750 56),Z6392,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4011 u72 72),Z7553,(R Z562 u76 76)⟩,⟨Z1383,(R Z4839 u72 72),Z1383,Z1383⟩,⟨(R u109 Z2116 109),Z5624,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2984 124),Z6580,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z926,Z4234,Z7805,Z926⟩,⟨(R u93 Z1498 93),Z5118,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z5782,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3261 u128 128),Z6806,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,Z6836,(R u65 Z26 65)⟩,⟨(R u20 Z990 20),Z4350,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1534 93),Z5148,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z5868,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3574,Z7083,Z244⟩,⟨Z1147,Z4552,Z1147,Z1147⟩,⟨Z1818,Z5292,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6156,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,Z7345,(R u65 Z434 65)⟩,⟨Z1307,(R Z4762 u72 72),Z1307,Z1307⟩,⟨Z1972,Z5537,Z1972,Z1972⟩,⟨(R u103 Z2829 103),Z6449,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z692 u16 16),Z4130,Z7637,(R Z692 u16 16)⟩,⟨Z1410,(R Z4869 u72 72),Z1410,Z1410⟩,⟨Z2180,Z5667,Z2180,Z2180⟩,⟨(R u124 Z3030 124),Z6678,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,Z6860,(R u65 Z63 65)⟩,⟨(R u20 Z1006 20),Z4404,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u93 Z1581 93),Z5181,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),Z5986,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z272,Z3620,Z7205,Z272⟩,⟨Z1179,Z4600,Z1179,Z1179⟩,⟨Z1847,Z5434,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6214,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z491,Z3866,Z7490,Z491⟩,⟨Z1336,(R Z4800 u72 72),Z1336,Z1336⟩,⟨(R u103 Z2023 103),Z5572,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6482,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4163,Z7692,(R u80 Z755 80)⟩,⟨(R u124 Z1446 124),Z5060,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2223 108),Z5710,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6743,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,Z6924,(R u1 Z100 1)⟩,⟨Z1091,Z4467,Z1091,Z1091⟩,⟨(R Z1654 u128 128),Z5233,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6022,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩⟩,⟨⟨Z306,Z3661,Z7244,Z306⟩,⟨(R u20 Z1206 20),Z4668,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u108 Z1864 108),Z5466,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6353,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z531,(R Z3984 u72 72),Z7520,Z531⟩,⟨Z1358,(R Z4824 u72 72),Z1358,Z1358⟩,⟨(R u56 Z2050 56),Z5606,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2934 113),Z6534,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4203,Z7746,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),Z5096,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z5742,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3202,Z6769,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3528,Z6979,(R u20 (R u12 Z149 12) 20)⟩,⟨Z1124,Z4507,Z1124,Z1124⟩,⟨Z1755,Z5258,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6080,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z356,Z3722,Z7314,Z356⟩,⟨(R (R Z1248 u72 72) u84 84),Z4705,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1946,Z5502,Z1946,Z1946⟩,⟨Z2770,Z6405,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z573 12),(R Z4022 u72 72),Z7568,(R u12 Z573 12)⟩,⟨Z1388,(R Z4844 u72 72),Z1388,Z1388⟩,⟨Z2133,Z5637,Z2133,Z2133⟩,⟨Z2989,Z6592,Z2989,Z2989⟩⟩,⟨⟨(R Z930 u84 84),Z4247,Z7844,(R Z930 u84 84)⟩,⟨(R u29 Z1502 29),Z5126,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z5800,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3268 64),Z6812,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3339,Z6842,(R u65 Z30 65)⟩,⟨(R u20 Z994 20),Z4368,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1553,Z5155,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z5958,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z251,Z3579,Z7095,Z251⟩,⟨Z1158,Z4562,Z1158,Z1158⟩,⟨Z1824,Z5298,Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6180,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3842,Z7354,(R u65 Z447 65)⟩,⟨Z1316,(R Z4769 u72 72),Z1316,Z1316⟩,⟨Z1976,Z5545,Z1976,Z1976⟩,⟨(R u103 Z2833 103),Z6454,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z696,Z4135,Z7641,Z696⟩,⟨Z1414,(R Z4875 u72 72),Z1414,Z1414⟩,⟨Z2209,Z5675,Z2209,Z2209⟩,⟨(R u124 Z3034 124),Z6714,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,Z6872,(R u65 Z67 65)⟩,⟨(R u20 Z1010 20),Z4422,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u93 Z1591 93),Z5192,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),Z5994,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z290,Z3637,Z7215,Z290⟩,⟨Z1186,Z4615,Z1186,Z1186⟩,⟨(R u108 Z1852 108),Z5442,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2605 113),Z6242,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3878,Z7496,(R Z506 u76 76)⟩,⟨Z1343,(R Z4804 u72 72),Z1343,Z1343⟩,⟨(R u103 Z2027 103),Z5580,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6500,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u80 Z760 80),Z4171,Z7707,(R u80 Z760 80)⟩,⟨(R u29 Z1469 29),Z5066,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,Z5716,Z2241,Z2241⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6752,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,Z6949,(R u65 Z115 65)⟩,⟨Z1102,Z4475,Z1102,Z1102⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5241,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),Z6035,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3679,Z7253,(R Z323 u39 39)⟩,⟨(R u56 Z1210 56),Z4675,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5474,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2713 113),Z6360,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z554,(R Z3996 u72 72),Z7533,Z554⟩,⟨Z1368,(R Z4828 u72 72),Z1368,Z1368⟩,⟨(R u103 Z2061 103),Z5611,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2965,Z6546,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4210,Z7771,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1490 93),Z5104,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z5754,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3208 u128 128),Z6774,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3536,Z6990,(R u20 Z160 20)⟩,⟨Z1133,Z4526,Z1133,Z1133⟩,⟨Z1761,Z5263,Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6114,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z363,Z3737,Z7322,Z363⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4730,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1951,Z5511,Z1951,Z1951⟩,⟨Z2780,Z6412,Z2780,Z2780⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4028 u72 72),Z7576,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1394,(R Z4850 u72 72),Z1394,Z1394⟩,⟨(R Z2158 u44 44),Z5645,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2999,Z6610,Z2999,Z2999⟩⟩,⟨⟨Z934,Z4252,Z934,Z934⟩,⟨(R u29 Z1506 29),Z5131,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z5806,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6820,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35564 ok35564)
