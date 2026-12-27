import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s38193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 6125057700878335901710) (lf 57349)) (node (lf 88859811120682653817520134) (lf 1117010368419266646) (lf 140753998102598) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 1008916274136809512) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104127590573) (lf 1071941933398343700) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9740205152082650513412) (lf 10939924520) (lf 738672806958759958) (lf 9740205152082650513412)) (node (lf 855780147877691534) (lf 819750799357165614) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436448841) (lf 963865983540903982) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028053) (lf 1130534359494672422) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697059469) (lf 1144000075715338268) (lf 9002839860469435924516) (lf 114908697059469)) (node (lf 135802505322663) (lf 1135024763506229334) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 9298167929425630068808) (lf 1827027) (lf 1827027)) (node (lf 136905775456441) (lf 1130531063778312272) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1515657) (lf 954870335063883822) (lf 8560172056890246201400) (lf 1515657)) (node (lf 16980091037) (lf 7527046288075924013086) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 747682759690207244) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 6789149491433807593480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3211609) (lf 1107963581578133518) (lf 1204363)) (node (lf 7046766631) (lf 918820095554846748) (lf 1153055658985029712) (lf 7046766631)) (node (lf 128107132035269) (lf 1144030862041055272) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438094895) (lf 137998776336406) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11476787339) (lf 112159850332227) (lf 7674674279463350894614) (lf 11476787339)) (node (lf 3691421747) (lf 1135006071808557108) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 9298059832039456702516) (lf 16309215443) (lf 16309215443)) (node (lf 69827109511283) (lf 1130531062167699512) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14161436819) (lf 98959536488483) (lf 8560226089090658467876) (lf 14161436819)) (node (lf 66524816023605) (lf 819740897712603164) (lf 66524816023605) (lf 66524816023605)) (node (lf 696349) (lf 9150593983432754987092) (lf 696349) (lf 696349)) (node (lf 141304224719037) (lf 138004682096728) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12819095695) (lf 1008911876090257472) (lf 1062950674377670712) (lf 12819095695)) (node (lf 17114325175) (lf 7896161313535881281566) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 1130534357749841932) (lf 7986815079) (lf 7986815079)) (node (lf 3195157) (lf 882780299661443080) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 6789140490831622602772) (lf 9463472261)) (node (lf 7181017131) (lf 954849992085504030) (lf 9076870070726705397868) (lf 7181017131)) (node (lf 44535388872717) (lf 7822230229749414133804) (lf 44535388872717) (lf 44535388872717)) (node (lf 893033) (lf 1130511269615927332) (lf 893033) (lf 893033))) (node (node (lf 112709673787525) (lf 139651064135806) (lf 8560226081394077073430) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 963875883037933632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 7527172407557188288576) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775308983) (lf 138001863344196) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295670933) (lf 117660831105064) (lf 9076861023945032040484) (lf 14295670933)) (node (lf 1414164371881738282) (lf 9297933718055750565916) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 17248821471) (lf 1130493675550572552) (lf 17248821471) (lf 17248821471)) (node (lf 140204310388959) (lf 1071986464089030764) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15100780689) (lf 1135017070347386952) (lf 140750642266180) (lf 15100780689)) (node (lf 1613893) (lf 1144008871808172072) (lf 1613893) (lf 1613893)) (node (lf 8121032777) (lf 137998239318030) (lf 8121032777) (lf 8121032777)) (node (lf 3260709) (lf 1153049057083326472) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 81369766608916) (lf 2617368583)) (node (lf 846771849111306380) (lf 136349106503720) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062963875027648652) (lf 9150503889449974857772) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 68727329415221) (lf 140754334023716) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 43432789794827) (lf 900827138327379996) (lf 1153055655092715542) (lf 43432789794827)) (node (lf 9002839869819446395028) (lf 1117004867438575692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135254830145686) (lf 9298167925027583557696) (lf 135254830145686) (lf 135254830145686)) (node (lf 66528440393817) (lf 16845045830) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14429708439) (lf 94568939372588) (lf 140748629000230) (lf 14429708439)) (node (lf 4362575925) (lf 8265042150715703230492) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1130533257969762312) (lf 1990887) (lf 1990887)) (node (lf 1157564759124410592) (lf 140753864188020) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 88255274414894044227608610) (lf 138546787237955) (lf 1071971067906097222) (lf 88255274414894044227608610)) (node (lf 8412670172896167502018) (lf 1116991671687872552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726059) (lf 1130493676355878932) (lf 15906726059) (lf 15906726059)) (node (lf 3211577) (lf 7674728317161321299980) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155655) (lf 3227975) (lf 7674584203072756809742) (lf 155655)) (node (lf 127005338427527) (lf 1135030259721961539) (lf 1098992666073038928) (lf 127005338427527)) (node (lf 48933166964745) (lf 112155421147176) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135037413930598572) (lf 140747891441684) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 110510650499207) (lf 94567664214060) (lf 8707601875600417259542) (lf 110510650499207)) (node (lf 1071961176664227982) (lf 95667175931950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709085556937) (lf 8265105211006091182126) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641074869) (lf 1130538757541249062) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9731940489) (lf 878296495940796446) (lf 882795692824231972) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 1144037460319125600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 9298122895628379537484) (lf 1728715) (lf 1728715)) (node (lf 141303956185273) (lf 1130534362313244752) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269907) (lf 1008905279020490804) (lf 1044936275599605816) (lf 1269907)) (node (lf 4362592287) (lf 8264925058224903012382) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 882790748511567884) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 8560036922513145774088) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 1044913185855569934) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1008892088102420508) (lf 140753058463832) (lf 3825541157)) (node (lf 127557309112516) (lf 1135030259721961512) (lf 127557309112516) (lf 127557309112516)) (node (lf 1144045712696983726) (lf 1130533258909286422) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1155085) (lf 116557896908867) (lf 9002839852772854530070) (lf 1155085)) (node (lf 16308936883) (lf 918834389206007862) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 8265096207105371308084) (lf 1744981) (lf 1744981)) (node (lf 69826975260727) (lf 1130534360702631992) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 46731190509573) (lf 105557411561507) (lf 9076734923155465437220) (lf 46731190509573)) (node (lf 11511308765289750364200) (lf 85767141785628) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101321431) (lf 9372081013107238862932) (lf 15101321431) (lf 15101321431)) (node (lf 1153060609606910140) (lf 17181139032) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1302685) (lf 1135014321366990912) (lf 8707908139066776682552) (lf 1302685)) (node (lf 1581121) (lf 783720896249823272) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 140747891376140) (lf 7449927719) (lf 7449927719)) (node (lf 3277079) (lf 936823494653034504) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 738671708655091732) (lf 10000375941)) (node (lf 11745452171) (lf 1134993977180651550) (lf 1153055660998295662) (lf 11745452171)) (node (lf 130306155323595) (lf 864785691690139692) (lf 130306155323595) (lf 130306155323595)) (node (lf 1990771) (lf 137999715860516) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049477) (lf 774708756574732316) (lf 1062931982679998486) (lf 95118293049477)) (node (lf 134702322573477) (lf 1144019868133081152) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 8265042170506912530496) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323415) (lf 1130533261996294212) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136283269) (lf 136352529055784) (lf 7674674288259443916838) (lf 117110136283269)) (node (lf 1548443) (lf 7084369465202851627036) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 1130504670667014152) (lf 942181) (lf 942181)) (node (lf 9445881521099197104318) (lf 1108015261108060268) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1843393) (lf 112163272900684) (lf 1044942872669519940) (lf 1843393)) (node (lf 97926681115943860034904130) (lf 900815587817930792) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 136904835915977) (lf 1044920335231418382) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211559) (lf 6051171644292049518604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 936830092259754004) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 810742500590780460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197523471) (lf 9150548925446248644652) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329300565) (lf 1130511269750145062) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 96216999387275) (lf 107212853329948) (lf 7674593222366639472676) (lf 96216999387275)) (node (lf 31339772698647) (lf 117657408553038) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 7896125307828606435400) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440164409) (lf 138004547862598) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 118209782145171) (lf 963864884029186092) (lf 1044926379995103270) (lf 118209782145171)) (node (lf 4094074925) (lf 9298077833243826683932) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 1130537656016338952) (lf 1925315) (lf 1925315)) (node (lf 1157564758855778496) (lf 666607517547266056) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 99517413499013) (lf 963886881576763476) (lf 130849266401350) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 100060793061416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 1130504671472320532) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 936825694213242892) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 9002749776382260445198) (lf 1138821)) (node (lf 1035927981061849222) (lf 711654512695427100) (lf 8781695128555888640080) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 1135019264605519912) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135037413527748780) (lf 747682760361295894) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13490004101) (lf 98966986424372) (lf 1153011674626949142) (lf 13490004101)) (node (lf 385069) (lf 1116988374764159022) (lf 385069) (lf 385069)) (node (lf 123159329734856) (lf 7896026217641687826484) (lf 123159329734856) (lf 123159329734856)) (node (lf 134705544077493) (lf 1130511270958104632) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 936828446616682632) (lf 1008893184392585246) (lf 90165859631140) (lf 936828446616682632)) (node (lf 1515577) (lf 711654505716105244) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 9298276018015710412876) (lf 1663131) (lf 1663131)) (node (lf 1153058410315186360) (lf 1130538760359821392) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1279055281468375052) (lf 900825483422728227) (lf 140749836959800) (lf 1279055281468375052)) (node (lf 8523341879) (lf 7379562407478526738462) (lf 8523341879) (lf 8523341879)) (node (lf 16443613413) (lf 1130517865075179532) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 828737102924939272) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 1153052356020912142) (lf 2483101701)) (node (lf 57728185999397) (lf 86871082598430) (lf 140753326932056) (lf 57728185999397)) (node (lf 127557309112456) (lf 7379481350381815316524) (lf 127557309112456) (lf 127557309112456)) (node (lf 1144045712696983726) (lf 1130538756467507222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9887652997285959254020) (lf 123154966773827) (lf 1153029266813255702) (lf 9887652997285959254020)) (node (lf 8929043885775664726162) (lf 1008906381753581622) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433477) (lf 7379562420672666271798) (lf 7852433477) (lf 7852433477)) (node (lf 140204444672243) (lf 1130538758749208632) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12147925139) (lf 109955995164712) (lf 1071946878650351652) (lf 12147925139)) (node (lf 136901614297269) (lf 1116978477548240924) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967038111) (lf 698134917183275016) (lf 14967038111) (lf 14967038111)) (node (lf 210015244697662) (lf 1071984265065775208) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1302673) (lf 109956397858851) (lf 9003074058645175894072) (lf 1302673)) (node (lf 17248559293) (lf 900814488306286632) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 1130485979371716622) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 936823495189987336) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3309943) (lf 747678907909849108) (lf 13221666949)) (node (lf 3020201997) (lf 100065222246440) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323589) (lf 7527172396562072010796) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662515) (lf 1130533259848810532) (lf 16443662515) (lf 16443662515))) (node (node (lf 6346382602072256233604) (lf 810733699330375708) (lf 140747555405846) (lf 6346382602072256233604)) (node (lf 134702591025317) (lf 963880281084444744) (lf 134702591025317) (lf 134702591025317)) (node (lf 1540279456911376406) (lf 8265060184905422045248) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 9372063017957968363734) (lf 1130537660042870852) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 47832446984211) (lf 783720904101576748) (lf 9002839861568947552294) (lf 47832446984211)) (node (lf 1564827) (lf 7527136358968959959068) (lf 1564827) (lf 1564827)) (node (lf 843811) (lf 137997836664840) (lf 843811) (lf 843811)) (node (lf 141304359002305) (lf 1099009161364930670) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 319523) (lf 1008918473160097859) (lf 1153049061109858372) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1008901980485435432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542600) (lf 1130534357884059662) (lf 128108541542600) (lf 128108541542600)) (node (lf 3326247) (lf 738667309400621068) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 13086867491) (lf 1098959680724205588) (lf 10134610055)) (node (lf 7449468967) (lf 918828891647868972) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 7379562416274619760686) (lf 1712209) (lf 1712209)) (node (lf 112434676557187076642734132) (lf 1130517866820010022) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 6420178585566483398790) (lf 963877533110681628) (lf 9002758795676143108132) (lf 6420178585566483398790)) (node (lf 93696104730989123407855654) (lf 139647641436238) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 1144024264971239496) (lf 53332287332425) (lf 53332287332425)) (node (lf 66527500640313) (lf 138005084799046) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659209) (lf 1135001675037114412) (lf 8781695105466144456742) (lf 10134659209)) (node (lf 12953559213) (lf 9371900838335818137628) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 140754333794312) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 6789140484234552836104) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284114751620) (lf 1117009268907638868) (lf 1099005860212703302) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 900825483422728232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501005) (lf 137998641971220) (lf 8389501005) (lf 8389501005)) (node (lf 3440961) (lf 9076861010750892507148) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 828740402667782158) (lf 1138823)) (node (lf 22542605918217) (lf 810733704497758236) (lf 8781713142954398154832) (lf 22542605918217)) (node (lf 57730333810761) (lf 139646433083432) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523735119) (lf 1130511268676403222) (lf 8523735119) (lf 8523735119))) (node (node (lf 1006739467) (lf 105562780491840) (lf 8560036930209727168534) (lf 1006739467)) (node (lf 368681) (lf 918833289694380084) (lf 368681) (lf 368681)) (node (lf 1008921229187940496) (lf 7527172400960118521908) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9150688575524852891828) (lf 1130517868027969592) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12013707411) (lf 94562496643112) (lf 1098968476817080356) (lf 12013707411)) (node (lf 35737953558569) (lf 9297870667660967264284) (lf 35737953558569) (lf 35737953558569)) (node (lf 1024097) (lf 1117015860944044110) (lf 1024097) (lf 1024097)) (node (lf 2056435) (lf 138004279394392) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 918841539252813888) (lf 9002947957855609290808) (lf 1302559)) (node (lf 12953575607) (lf 9150485867354883948574) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 1130531059214909452) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 8707691939896383438856) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 675621313871790100) (lf 4630618117)) (node (lf 7046766601) (lf 819742003264143390) (lf 140753998102616) (lf 7046766601)) (node (lf 15772246155) (lf 7895990184446622285868) (lf 15772246155) (lf 15772246155)) (node (lf 7449944145) (lf 1130494776941264932) (lf 7449944145) (lf 7449944145))) (node (node (lf 95118293049483) (lf 138549405024380) (lf 1062931982679851030) (lf 95118293049483)) (node (lf 31339638464533) (lf 900825488254632000) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 9150485880549023481910) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672215) (lf 138001863196740) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12147990677) (lf 112163272884264) (lf 8781695104366632828964) (lf 12147990677)) (node (lf 136902151184565) (lf 7084324429206577840156) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510288977) (lf 698139315229851656) (lf 6510288977) (lf 6510288977)) (node (lf 141304358953183) (lf 1108013062084804712) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1286289) (lf 963880282359513160) (lf 1153055657374416952) (lf 1286289)) (node (lf 581699) (lf 963864884028997672) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 828747553117241358) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 1071931485487562760) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 8560117993903508357140) (lf 1543577607)) (node (lf 95119232770189) (lf 9664315432) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697860) (lf 9298059827641410191404) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224480056519836713138) (lf 1130537657895387172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7527046286980775231620) (lf 864780749122306076) (lf 9076861016248450646038) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 112159850348620) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254830145746) (lf 9150539929242110165056) (lf 135254830145746) (lf 135254830145746)) (node (lf 9372063017957162926262) (lf 140754334285892) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10256777044238822162438) (lf 864785697394393132) (lf 1153029267886997542) (lf 10256777044238822162438)) (node (lf 2056371) (lf 8265006121918684200988) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 137997836812296) (lf 1990885) (lf 1990885)) (node (lf 141304224751841) (lf 140753461534830) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1466531) (lf 1144026463994478659) (lf 1153056757691367492) (lf 1466531)) (node (lf 117111478853765) (lf 900818886352863272) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 140747891392526) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 8707601870102859120652) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 107212853870620) (lf 9076861015148939018260) (lf 1122313)) (node (lf 131403384971431) (lf 1008900884195442732) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412361) (lf 9371846805035894243374) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576213) (lf 1130531060959739942) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 783713206245908614) (lf 1116999920441557020) (lf 7674674287159932289060) (lf 783713206245908614)) (node (lf 135802102669479) (lf 1135023663994601556) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 9150548940839411433544) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775554793) (lf 17181925446) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416376969) (lf 900815593925050414) (lf 1153052357631524902) (lf 12416376969)) (node (lf 12685058205) (lf 774706000279437342) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 1130484879725854732) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 738665111585325064) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 1144030866671910996) (lf 140753326932038) (lf 30239724216359)) (node (lf 44535120453701) (lf 918844280247222312) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639757) (lf 1044920335634071572) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178821) (lf 7674521152677973508110) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 6789140487533087719438) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1135024762163740739) (lf 1044949469739286608) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 1117002666804314152) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307497500845) (lf 1130534358286712852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1188989886728839174) (lf 9664225320) (lf 7674584207470803320854) (lf 1188989886728839174)) (node (lf 1071961176664260774) (lf 864786795630952494) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223437) (lf 1008901980485697582) (lf 6510223437) (lf 6510223437)) (node (lf 139104933028021) (lf 1098969578946330662) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956873) (lf 1144021518205829148) (lf 1153022670682914852) (lf 9731956873)) (node (lf 135801968320663) (lf 1144031962760986710) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 1008918473160114252) (lf 1827019) (lf 1827019)) (node (lf 141303956283625) (lf 1062963871671484496) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101165137297544) (lf 1135002771931029550) (lf 1153029269094957112) (lf 101165137297544)) (node (lf 9298023808193998979228) (lf 7822194193255813709854) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7852564549) (lf 1130494775330652172) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 747672309632122888) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3277145) (lf 936826793724870670) (lf 1335435)) (node (lf 31338833174537) (lf 85771571281948) (lf 1062977062656868440) (lf 31338833174537)) (node (lf 114912455598217) (lf 1117010363385823272) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 1044920335768289302) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624270987) (lf 112163273441356) (lf 828744800714293270) (lf 13624270987)) (node (lf 7717969971) (lf 1144013271063314484) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 9371846808334429126708) (lf 14430134419) (lf 14430134419)) (node (lf 69827109511255) (lf 1062950677531951160) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7748434236364146507923) (lf 98966985670696) (lf 8707800041680603316260) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 864776894657396764) (lf 66524279119913) (lf 66524279119913)) (node (lf 1024077) (lf 9298167936022699835476) (lf 1024077) (lf 1024077)) (node (lf 1153060609606975724) (lf 138005084799064) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14966579343) (lf 1008913531800387648) (lf 1071957873766629432) (lf 14966579343)) (node (lf 12819226783) (lf 9150539910550412492830) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 1098963530625744908) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 8560172030501967134728) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 7231862348601457147924) (lf 10000343173)) (node (lf 11745468587) (lf 963857191340261406) (lf 9076897092324469669996) (lf 11745468587)) (node (lf 59928820162573) (lf 9150395803058917769260) (lf 59928820162573) (lf 59928820162573)) (node (lf 893009) (lf 90170355925028) (lf 893009) (lf 893009))) (node (node (lf 95118293082253) (lf 711654507528044572) (lf 9076734915458884042774) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 1008911879311720512) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134154714382484) (lf 900825483825446976) (lf 134154714382484) (lf 134154714382484)) (node (lf 140204310421719) (lf 1044942876092203076) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516339626117) (lf 123156241842216) (lf 1153051257985663012) (lf 99516339626117)) (node (lf 1564861) (lf 7084333436405832597532) (lf 1564861) (lf 1564861)) (node (lf 17248821457) (lf 747682759421771784) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099734106334) (lf 1130534364192292972) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15101075613) (lf 1144024267454660680) (lf 936856480538820676) (lf 15101075613)) (node (lf 46734412161093) (lf 810743593928343592) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032745) (lf 936833944174329870) (lf 8121032745) (lf 8121032745)) (node (lf 3309861) (lf 9076861008551869251592) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 1044916484390305812) (lf 4764852231)) (node (lf 1062952877763674276) (lf 138548129792040) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806791) (lf 963864884029276204) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727597867093) (lf 828753601303609382) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43433863667727) (lf 918820090991370268) (lf 1153056754604359702) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 1135019265948090444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 9371954901322555981888) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393785) (lf 127553751547974) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159239) (lf 107213927071788) (lf 936839987864404006) (lf 12282159239)) (node (lf 4362575917) (lf 9298059818845317169180) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 1071941932593037320) (lf 1892547) (lf 1892547)) (node (lf 1157564759124410560) (lf 140754334679156) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 88255274378863047984037892) (lf 138551552344142) (lf 1107999865461932102) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 864791188308672552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943819) (lf 747682760227078164) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 882782498684698636) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 738668410120208398) (lf 548871)) (node (lf 819750800901554310) (lf 1144037459110920259) (lf 1107999865461997648) (lf 819750800901554310)) (node (lf 57729259986953) (lf 954875276826345512) (lf 57729259986953) (lf 57729259986953)) (node (lf 1067481769849749676) (lf 140754333892628) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13490004103) (lf 107213927612460) (lf 8781388851895389683734) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 954858788178526254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724066449) (lf 9150593962542034059310) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461525) (lf 140748629696550) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114908697043081) (lf 900827138461597726) (lf 8560172045895129923620) (lf 114908697043081)) (node (lf 9076626847213796245654) (lf 1135043455203901560) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 9150593979034708475980) (lf 2056403) (lf 2056403)) (node (lf 1153058410315284712) (lf 1098992668690514000) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269899) (lf 900819991971561526) (lf 1062950674377523256) (lf 1269899)) (node (lf 8523358271) (lf 9371729702649489375262) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 85221546967052) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 8707610875103090622472) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1062927584633487374) (lf 1089541)) (node (lf 2751766537) (lf 1116978479159509020) (lf 1071986461069115480) (lf 2751766537)) (node (lf 114362699776136) (lf 1144037459110920232) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407344877742) (lf 1071941933532561430) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 24740957888523) (lf 116561319952468) (lf 9076626829067826954262) (lf 24740957888523)) (node (lf 12282388627) (lf 100065222443062) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 9150539922645040398388) (lf 64327403610181) (lf 64327403610181)) (node (lf 65428660084791) (lf 1098979474550980664) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 46732801187861) (lf 105564055535656) (lf 1153035864822644772) (lf 46732801187861)) (node (lf 11511308769138242388008) (lf 954848888546983964) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 17114603743) (lf 9372062999808240975958) (lf 17114603743) (lf 17114603743)) (node (lf 1139548161054703804) (lf 17181925464) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10671595665) (lf 1144019866924638272) (lf 8781695115361749106744) (lf 10671595665)) (node (lf 1441187619047702584) (lf 810742494416699432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798663) (lf 140754333827084) (lf 7986798663) (lf 7986798663)) (node (lf 3293463) (lf 74772696842248) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3309941) (lf 8560027921910960783380) (lf 11074117765)) (node (lf 15772016811) (lf 94567664025640) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 7896071249239915102252) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 1044925283906158628) (lf 7986913395) (lf 7986913395))) (node (node (lf 112710479093893) (lf 774704902311346204) (lf 1071939182068957206) (lf 112710479093893)) (node (lf 134702322573461) (lf 918844284810657864) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 9298059838636526469184) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323383) (lf 1071964473856475204) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7822230220957683957892) (lf 138549404860456) (lf 828753596807315494) (lf 7822230220957683957892)) (node (lf 2056381) (lf 7822239228152575868956) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 882790748243132424) (lf 827459) (lf 827459)) (node (lf 9408965512754617893054) (lf 1130538762238869612) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15101075601) (lf 954875276826345539) (lf 1062957271447437380) (lf 15101075601)) (node (lf 97926090784102505085681668) (lf 918829986595848232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835899593) (lf 1130531059349127182) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227943) (lf 6051207673089068548108) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 1044916484390453268) (lf 9597689991)) (node (lf 1062952877763625100) (lf 819749699845537836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1504262754050629702) (lf 819750794927980590) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 68727329169461) (lf 91269867552806) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96216999387271) (lf 954848888547205148) (lf 747687704002871332) (lf 96216999387271)) (node (lf 65424767508519) (lf 123154966773838) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 963880277192065096) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077785) (lf 130852286480454) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 118209782210711) (lf 963877534184423468) (lf 1062940778773020710) (lf 118209782210711)) (node (lf 4094074909) (lf 954848888547295260) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 1107970729612066824) (lf 1925283) (lf 1925283)) (node (lf 1157563659344150720) (lf 675614716802023432) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 125906229502117) (lf 1008922871206674499) (lf 134148203937862) (lf 125906229502117)) (node (lf 47834058006599) (lf 963870381587218472) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501035) (lf 882790749048438804) (lf 8389501035) (lf 8389501035)) (node (lf 3350935) (lf 8560226075896518934540) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 9076536752677232869390) (lf 1204357)) (node (lf 8486322024707295297670) (lf 85771570970652) (lf 9003056057440805912656) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 1144026463994478632) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 1130494776001740822) (lf 1957999) (lf 1957999))) (node (node (lf 13490069641) (lf 98965710725172) (lf 6789149499130388987926) (lf 13490069641)) (node (lf 385065) (lf 1135002773273673774) (lf 385065) (lf 385065)) (node (lf 114912656949392) (lf 7379562419573154644020) (lf 114912656949392) (lf 114912656949392)) (node (lf 9298276040563618513108) (lf 101165472202808) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1204243) (lf 1116999920575774750) (lf 1044925280483328036) (lf 1204243)) (node (lf 35737953558581) (lf 6346391615862070296604) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126021966727823514) (lf 963886874261880910) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 1153058410180968632) (lf 140751448268880) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537312397) (lf 900825483422752832) (lf 936849883469054008) (lf 10537312397)) (node (lf 4228243487) (lf 7527136360068471586846) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 85221547114508) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 7674674271766769500168) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 6051207677487115059220) (lf 4630585349)) (node (lf 57727112224777) (lf 774706006990356510) (lf 140753461166168) (lf 57727112224777)) (node (lf 1044949476249731208) (lf 7527055302971760164908) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976937) (lf 140747891458070) (lf 7449976937) (lf 7449976937))) (node (node (lf 9887797121270128132100) (lf 123158389719136) (lf 936831191234428950) (lf 9887797121270128132100)) (node (lf 1482805) (lf 1116992772810670134) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 7527136373262611120182) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538391) (lf 140749837656120) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14295408787) (lf 109964249595944) (lf 1107975676206186532) (lf 14295408787)) (node (lf 12953526455) (lf 1134992876326158364) (lf 12953526455) (lf 12953526455)) (node (lf 17114587295) (lf 1130480481410842632) (lf 17114587295) (lf 17114587295)) (node (lf 210015244632126) (lf 1130534363923857512) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1581215) (lf 109964249645128) (lf 9076861034940148318264) (lf 1581215)) (node (lf 17248559289) (lf 918828887084204072) (lf 17248559289) (lf 17248559289)) (node (lf 16577798375) (lf 738675560569667598) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 8560226073697495678984) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 8560036929110215540756) (lf 13221798021)) (node (lf 7315234853) (lf 105562780467240) (lf 7315234853) (lf 7315234853)) (node (lf 114912724033677) (lf 900814488709169196) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 1071946881670430756) (lf 16577880275) (lf 16577880275))) (node (node (lf 7526974222789667537028) (lf 878300893853155356) (lf 9003056025554968707094) (lf 7526974222789667537028)) (node (lf 134702591025301) (lf 1008916277358231624) (lf 134702591025301) (lf 134702591025301)) (node (lf 1540295949653041174) (lf 9150503900445091135552) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 9372063017957968363702) (lf 1107993270875504708) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47832447049751) (lf 878297596391964716) (lf 9076626837863919976486) (lf 47832447049751)) (node (lf 2056383) (lf 864776895597117468) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 936833943771676680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358969569) (lf 1130537662861443182) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1351843) (lf 1008918479804039244) (lf 9076861041537218084932) (lf 1351843)) (node (lf 117111747322053) (lf 1144009971319816232) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117020816129425608) (lf 1098963530759962638) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244337) (lf 7674584201973245181964) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 116561319460899) (lf 140747421188116) (lf 11208351879)) (node (lf 7449468943) (lf 94567664304172) (lf 7449468943) (lf 7449468943)) (node (lf 44535523156041) (lf 8265006131814288850990) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104933028083) (lf 91269867700262) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 711647915559436422) (lf 1008892084880957468) (lf 1153012775078117412) (lf 711647915559436422)) (node (lf 93696104730989123407855638) (lf 963886878154211412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 7896161336625625464904) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466033208) (lf 135250333057094) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416376981) (lf 1135014320024813612) (lf 9003056034351061729318) (lf 12416376981)) (node (lf 12953559197) (lf 9298167905236374257692) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 698136016963354636) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 7231862342004387381256) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682161262724) (lf 1135023662652096579) (lf 1108013059601662022) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 954868679756480552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 936833944576983060) (lf 8389500973) (lf 8389500973)) (node (lf 3506497) (lf 6051198666989325418510) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1153022669206519822) (lf 1204359)) (node (lf 57727112241189) (lf 819740903752515612) (lf 9076861048134287851600) (lf 57727112241189)) (node (lf 48933703852041) (lf 963886874261880872) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523735087) (lf 85222218055702) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 107215269789760) (lf 8707610882799672016918) (lf 9597722763)) (node (lf 532525) (lf 954862086713409588) (lf 532525) (lf 532525)) (node (lf 14430150867) (lf 7822320306140008218676) (lf 14430150867) (lf 14430150867)) (node (lf 9298262528114529304756) (lf 101165472350264) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14161191059) (lf 107213926793256) (lf 1107975676206039076) (lf 14161191059)) (node (lf 66524816023607) (lf 774704900767809564) (lf 66524816023607) (lf 66524816023607)) (node (lf 794653) (lf 9150548947436481200212) (lf 794653) (lf 794653)) (node (lf 2056427) (lf 129752774836312) (lf 2056427) (lf 2056427))) (node (node (lf 157234323775510) (lf 954868679756505152) (lf 9076734934150581715000) (lf 157234323775510)) (node (lf 12953575599) (lf 8265060166213724373022) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 1062934733606715404) (lf 15369543845) (lf 15369543845)) (node (lf 3162383) (lf 1153022668803866632) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 8559964871516177481748) (lf 2483200005)) (node (lf 57728185999369) (lf 864777999537930270) (lf 8781713156148537688168) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 9371729710346070769708) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909417) (lf 828752501791981604) (lf 909417) (lf 909417))) (node (node (lf 112710479093899) (lf 138548129792067) (lf 1098960780235685910) (lf 112710479093899)) (node (lf 64325255864357) (lf 918839886764146752) (lf 64325255864357) (lf 64325255864357)) (node (lf 134154714497220) (lf 8265060179407863906358) (lf 134154714497220) (lf 134154714497220)) (node (lf 140204444672183) (lf 936856485035114564) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14295474325) (lf 13086867496) (lf 9003056033251550101540) (lf 14295474325)) (node (lf 16711622837) (lf 7527046286976412385308) (lf 16711622837) (lf 16711622837)) (node (lf 193520556769360) (lf 1130484879457419272) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304358953151) (lf 1130538761970434152) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1581213) (lf 963880284506996808) (lf 936856480001867844) (lf 1581213)) (node (lf 1614019) (lf 1008900880973791272) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1130504671069667342) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 1098953083654438920) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 9002839851673342902292) (lf 2617319431)) (node (lf 130303739125925) (lf 116557896908840) (lf 130303739125925) (lf 130303739125925)) (node (lf 936861435992506508) (lf 918828887218683948) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007157) (lf 1107975678689460260) (lf 2007157) (lf 2007157))) (node (node (lf 7527046286980976582788) (lf 864776894858919964) (lf 1153051257046138902) (lf 7527046286980976582788)) (node (lf 6936804533563976614036) (lf 954875280852942924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122060220809366) (lf 9298113881832055013440) (lf 122060220809366) (lf 122060220809366)) (node (lf 9372058511608756486326) (lf 114359611818054) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12282159251) (lf 900827139401121836) (lf 91265371258918) (lf 12282159251)) (node (lf 1400987) (lf 9150449837458353291292) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 1044920334828765192) (lf 1876163) (lf 1876163)) (node (lf 141304224751809) (lf 140754334629998) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1351717) (lf 1144026468625399884) (lf 114355115524166) (lf 1351717)) (node (lf 125907571875973) (lf 918833285130780712) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449976939) (lf 140754333843470) (lf 7449976939) (lf 7449976939)) (node (lf 3408183) (lf 1153011673955860492) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188972292462395396) (lf 86871082819614) (lf 6125057705276382412822) (lf 1188972292462395396)) (node (lf 131404458746023) (lf 1116987275252531244) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465225) (lf 918829986730311726) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576181) (lf 1062940781927301158) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 783713206178758790) (lf 1134996726765027356) (lf 828752497295687716) (lf 783713206178758790)) (node (lf 135802102669463) (lf 1144030863249358932) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900403601495457864) (lf 9298122893429356281928) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775554745) (lf 114359611883600) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220745) (lf 918841538044854318) (lf 1153056755678101542) (lf 1220745)) (node (lf 16980091061) (lf 900806791724859422) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 698140415009931276) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 8560027915313891016712) (lf 3293443) (lf 3293443))) (node (node (lf 56628540153895) (lf 1008923970718318659) (lf 140753461166150) (lf 56628540153895)) (node (lf 48933166964805) (lf 109956397858856) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127639725) (lf 1130531059751780372) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195205) (lf 675618015336906766) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7231862345302922264590) (lf 155653)) (node (lf 100617059360903) (lf 1144031966183538774) (lf 1062963868517204048) (lf 100617059360903)) (node (lf 44535120453641) (lf 1135017065582231592) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127393965) (lf 1130537656821645332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1188989886728839172) (lf 13087408168) (lf 738672808166719510) (lf 1188989886728839172)) (node (lf 1071952929991475342) (lf 900815592649981998) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223433) (lf 7896161322331974303790) (lf 6510223433) (lf 6510223433)) (node (lf 136905641205973) (lf 1130537658029604902) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114908697059465) (lf 107212987236382) (lf 882795691616272420) (lf 114908697059465)) (node (lf 7010591510958326464662) (lf 1117015862554853472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 8265096220299510841420) (lf 2056415) (lf 2056415)) (node (lf 141303956283577) (lf 1130533262801600592) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1286299) (lf 900818886352863267) (lf 936849882932101176) (lf 1286299)) (node (lf 4362592311) (lf 7895981169550786134046) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 828747552983023628) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 7674593206973476683784) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3293529) (lf 8781587005880947834894) (lf 1597579)) (node (lf 57728185999399) (lf 954848892573876252) (lf 1071984262045827160) (lf 57728185999399)) (node (lf 128106595131529) (lf 1144031961552699432) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452463) (lf 1130531059885998102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13624500363) (lf 9664315459) (lf 8560117995003019984918) (lf 13624500363)) (node (lf 12282405043) (lf 864791193677463606) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 8265060178308352278580) (lf 16309182611) (lf 16309182611)) (node (lf 69827109511223) (lf 1130533261190987832) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1220629) (lf 100059182333987) (lf 8781587017975575740452) (lf 1220629)) (node (lf 66524816023593) (lf 900805692213231644) (lf 66524816023593) (lf 66524816023593)) (node (lf 630813) (lf 9371954912317672259668) (lf 630813) (lf 630813)) (node (lf 9445872513900345131196) (lf 135250333057112) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105014031999119) (lf 1135012670153392192) (lf 1107986671322464312) (lf 105014031999119)) (node (lf 17114325167) (lf 9150548917749667250206) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 1130537656284774412) (lf 7047274535) (lf 7047274535)) (node (lf 3162391) (lf 9076680864566774104072) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 738671707447132180) (lf 11074084997)) (node (lf 11611234443) (lf 1008893187614048286) (lf 1153055660864077932) (lf 11611234443)) (node (lf 59928551661581) (lf 9297969755648862617644) (lf 59928551661581) (lf 59928551661581)) (node (lf 860241) (lf 137999715713060) (lf 860241) (lf 860241))) (node (node (lf 112710479126669) (lf 89620666974236) (lf 1153035863883120662) (lf 112710479126669)) (node (lf 101716973740197) (lf 1116998270368809024) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 7822320312737077985344) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 1130531062973005892) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117108525670533) (lf 123151745310760) (lf 1153052357497307172) (lf 117108525670533)) (node (lf 1548467) (lf 783712102304301084) (lf 1548467) (lf 1548467)) (node (lf 140752589668560) (lf 1130494775062216712) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445881521099734106302) (lf 1099008061853302892) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1581201) (lf 1144024269602144328) (lf 8560226106682844512324) (lf 1581201)) (node (lf 55531042086981) (lf 819750793317302312) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047028777) (lf 1130517865209397262) (lf 7047028777) (lf 7047028777)) (node (lf 3326245) (lf 1153051256106614792) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 1098959680724058132) (lf 2617434119)) (node (lf 1062944631225090188) (lf 139647641436200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523106831) (lf 7896161321232462676012) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867061) (lf 1130504672680280102) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9961448981879698046982) (lf 918841536836894748) (lf 6789149506826970382372) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 1144026465202847820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 9372062987713613070400) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440295513) (lf 138004279394374) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429642887) (lf 954857689941966892) (lf 8560226090190170095654) (lf 14429642887)) (node (lf 4362575901) (lf 7822338307344378200092) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 1130534357481406472) (lf 1892515) (lf 1892515)) (node (lf 9482770506747171569856) (lf 140753998405750) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 88255274414891845003001860) (lf 963886879429279828) (lf 140751447654470) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 900819985864507432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943787) (lf 1130494775867523092) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 76971720097804) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 8560027918612425900046) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 1144052852273938499) (lf 140751447720016) (lf 1035927981531652258)) (node (lf 48933703852101) (lf 1008918473160097832) (lf 48933703852101) (lf 48933703852101)) (node (lf 1135037413930401964) (lf 738675561106538518) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731907717) (lf 95668451541038) (lf 9002749780780306956310) (lf 9731907717)) (node (lf 3154485289) (lf 963865987433283630) (lf 3154485289) (lf 3154485289)) (node (lf 123709085556881) (lf 7379517383576880857140) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664461493) (lf 140754334040102) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14026940557) (lf 954870333990141982) (lf 1153029267752779812) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 1144050654458658936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 9298167931624653324364) (lf 1728667) (lf 1728667)) (node (lf 1153058410315284664) (lf 1130537660848177232) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1286173) (lf 900827140072210486) (lf 1098979471933358136) (lf 1286173)) (node (lf 4228309039) (lf 9150395795362336374814) (lf 4228309039) (lf 4228309039)) (node (lf 15638241477) (lf 137998105100300) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 1153012773199069192) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3490145) (lf 1107963581578280974) (lf 872488965)) (node (lf 7046766629) (lf 1134992877669023772) (lf 1099008059235991640) (lf 7046766629)) (node (lf 1044949476249731208) (lf 1135043453861691432) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139654017663150) (lf 1130534358420930582) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 42333143932939) (lf 117657408553027) (lf 1153022669743390742) (lf 42333143932939)) (node (lf 16308953267) (lf 954863186225037366) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 9150593965840568942644) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975031351) (lf 1130537659237564472) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182981059645083369476) (lf 109955994943523) (lf 1044925280483475492) (lf 10182981059645083369476)) (node (lf 106115288719541) (lf 963856087935942684) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321375) (lf 9298276029010826690656) (lf 15101321375) (lf 15101321375)) (node (lf 2089087) (lf 1062977065811017832) (lf 2089087) (lf 2089087))) (node (node (lf 12953313437) (lf 918844280247222307) (lf 9003056044246666379320) (lf 12953313437)) (node (lf 17248559295) (lf 819749693805658152) (lf 17248559295) (lf 17248559295)) (node (lf 7986798631) (lf 698139315632504846) (lf 7986798631) (lf 7986798631)) (node (lf 3326231) (lf 1044909887320539144) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 8707601874500905631764) (lf 13221601413)) (node (lf 15771984011) (lf 95667175669800) (lf 15771984011) (lf 15771984011)) (node (lf 112713566560397) (lf 8265006130714777223212) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 1130531060825522212) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835717) (lf 878296495806578716) (lf 1098960780235833366) (lf 112711552835717)) (node (lf 103916265447589) (lf 109960827093064) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 9371846814931498893376) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 1130534361507938372) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 138551552344104) (lf 8560118003799113007142) (lf 1237015)) (node (lf 1564851) (lf 9297978754052024352796) (lf 1564851) (lf 1564851)) (node (lf 827427) (lf 1130511267736879112) (lf 827427) (lf 827427)) (node (lf 141304359002361) (lf 140753327317100) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1008911880251736208) (lf 954875284275494988) (lf 1071964470836396100) (lf 1008911880251736208)) (node (lf 97926681079912863791333380) (lf 95662746484776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425608) (lf 1062934733740933134) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260711) (lf 675616915825278988) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 1062930883168370708) (lf 10134560903)) (node (lf 1433647) (lf 864785696119324716) (lf 1433647) (lf 1433647)) (node (lf 1504246261309030414) (lf 7896026214343152943150) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 112434676557187077582258228) (lf 137999849930790) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 96217938911371) (lf 954870333855924252) (lf 8560036937906308562980) (lf 96217938911371)) (node (lf 65424767508503) (lf 136349106503758) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526963769431) (lf 1008916274136858696) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 138004682096710) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7896026205551422750854) (lf 1008913530458210348) (lf 1071947978161979430) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 8265096193911231774748) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 1130538755527983112) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 1153003977105915912) (lf 3162371) (lf 3162371))) (node (node (lf 810742502000967812) (lf 1008922877850550356) (lf 17180590150) (lf 810742502000967812)) (node (lf 98531217821735768226848834) (lf 1008906378532012072) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68726792478797) (lf 1130511268542185492) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375425) (lf 1062926485121859596) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 7674593210272011567118) (lf 1335429)) (node (lf 2751782949) (lf 774704907478728732) (lf 9076843033735778336848) (lf 2751782949)) (node (lf 48933166948361) (lf 117653516173352) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735147) (lf 828747553654112278) (lf 8523735147) (lf 8523735147))) (node (node (lf 900799099506311300) (lf 100066498052150) (lf 747680006213517334) (lf 900799099506311300)) (node (lf 532527) (lf 819754097892048948) (lf 532527) (lf 532527)) (node (lf 123159329734800) (lf 8265006135112823734324) (lf 123159329734800) (lf 123159329734800)) (node (lf 9298276040563618513076) (lf 138001057890360) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1543675923) (lf 1134993975838007326) (lf 1062939679261245476) (lf 1543675923)) (node (lf 31339772813353) (lf 7084261378811794538524) (lf 31339772813353) (lf 31339772813353)) (node (lf 794709) (lf 1117009263874179150) (lf 794709) (lf 794709)) (node (lf 2072827) (lf 140754334384208) (lf 2072827) (lf 2072827))) (node (node (lf 103914386137229) (lf 900827140743299136) (lf 8560226100085774745656) (lf 103914386137229)) (node (lf 8523341871) (lf 7822284265248361283614) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 137998105247756) (lf 15906676901) (lf 15906676901)) (node (lf 3178765) (lf 828737104132898824) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 6124994653782087483412) (lf 1409392645)) (node (lf 3825541129) (lf 783713206245113886) (lf 1108019656671527000) (lf 3825541129)) (node (lf 15772262603) (lf 783720898397323308) (lf 15772262603) (lf 15772262603)) (node (lf 7449976913) (lf 140754333909014) (lf 7449976913) (lf 7449976913))) (node (node (lf 95117487743115) (lf 136349106503747) (lf 82469278236694) (lf 95117487743115)) (node (lf 64325255864371) (lf 1135007171320184886) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308436063486509076) (lf 7822284278442500816950) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905775538359) (lf 140754334187576) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117110136283283) (lf 112155286634531) (lf 140748494929956) (lf 117110136283283)) (node (lf 16711622839) (lf 1144000075715117084) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621446814) (lf 698136016694919176) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1720444884563640382) (lf 1099005862830047336) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1843359) (lf 954873077803057187) (lf 1153051259327840312) (lf 1843359)) (node (lf 1153027620231151800) (lf 94563234840616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 747682759824424974) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 1153035862943596552) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3449251) (lf 828743699994705940) (lf 1105927)) (node (lf 7315234829) (lf 109960827043880) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323533) (lf 7822320301741961707564) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880243) (lf 1130534359360454692) (lf 16577880243) (lf 16577880243))) (node (node (lf 7527046280383705464964) (lf 819740898585133084) (lf 9076843001849941131286) (lf 7527046280383705464964)) (node (lf 103915996881045) (lf 1117002668415320136) (lf 103915996881045) (lf 103915996881045)) (node (lf 1540295949585793046) (lf 9298077853035035983936) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 9372063017957968232630) (lf 1130538759554515012) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10256632915856606773254) (lf 810742501865848876) (lf 1153022670817132582) (lf 10256632915856606773254)) (node (lf 1466539) (lf 7822284264148849655836) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1130517864806744072) (lf 1892581) (lf 1892581)) (node (lf 141304358969537) (lf 1108016360619688046) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1368227) (lf 1135019267223158860) (lf 1153051260133146692) (lf 1368227)) (node (lf 125907840344261) (lf 819754091852234792) (lf 125907840344261) (lf 125907840344261)) (node (lf 136355080093896) (lf 1107970730014720014) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375413) (lf 738667310608580620) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 89620667826204) (lf 9003056024455457079316) (lf 11208417415)) (node (lf 61026049777679) (lf 954857688666898476) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 900815588220796974) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641320661) (lf 137999850078246) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 783705509597364358) (lf 1008913529384468508) (lf 7231952429390097743908) (lf 783705509597364358)) (node (lf 93696104730988573316399126) (lf 1008922874427998292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769417) (lf 9150539933640156676168) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543862660726840) (lf 138005219033158) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1237129) (lf 1144008871808360492) (lf 1153049059096592422) (lf 1237129)) (node (lf 16980123837) (lf 9371954881531346681884) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 1130481581190922252) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 738665110377365512) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113556504708) (lf 1135023667417153620) (lf 140753058463814) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 1008911876090232872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315497005) (lf 1130517865612050452) (lf 7315497005) (lf 7315497005)) (node (lf 3522881) (lf 6051207674188580175886) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 936826793187917838) (lf 1335431)) (node (lf 3825541159) (lf 864776900026302492) (lf 1153051260938453072) (lf 3825541159)) (node (lf 57729796874249) (lf 1117009263874179112) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449731119) (lf 137998776188950) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 109960827043907) (lf 1153012774138593302) (lf 11476770955)) (node (lf 532521) (lf 1008905282241953844) (lf 532521) (lf 532521)) (node (lf 16309199059) (lf 7896107282434980642868) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040562678857908) (lf 138001058037816) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12013723795) (lf 95668450738216) (lf 140748494782500) (lf 12013723795)) (node (lf 66524279136297) (lf 783712100156768284) (lf 66524279136297) (lf 66524279136297)) (node (lf 696397) (lf 9298122900026426048596) (lf 696397) (lf 696397)) (node (lf 1711436585663037500) (lf 138004547862616) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 157234323775502) (lf 954870336271843392) (lf 1153035866164822072) (lf 157234323775502)) (node (lf 17114341567) (lf 9150503881753393463326) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 1130533258238197772) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 882780298453483528) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 9002686729286012026900) (lf 4630683653)) (node (lf 1400875) (lf 918821195066474526) (lf 9076861061328427384936) (lf 1400875)) (node (lf 1679437) (lf 7379508371979579588652) (lf 1679437) (lf 1679437)) (node (lf 909393) (lf 1130504672546062372) (lf 909393) (lf 909393))) (node (node (lf 112711552835723) (lf 138551552508028) (lf 140747555258390) (lf 112711552835723)) (node (lf 64325255864341) (lf 105562780581952) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112082825364) (lf 9150539923744552026166) (lf 117112082825364) (lf 117112082825364)) (node (lf 136905775440087) (lf 1130517868833275972) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12147925125) (lf 116553870016547) (lf 9076843009546522525732) (lf 12147925125)) (node (lf 16711688377) (lf 7822194192156302082076) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490641) (lf 698140414741495816) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887647) (lf 140753058881640) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1843357) (lf 1117002669690388552) (lf 107758045675588) (lf 1843357)) (node (lf 1663171) (lf 1116987273641295912) (lf 1663171) (lf 1663171)) (node (lf 1108016365787996326) (lf 882790748645785614) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3195173) (lf 1107960283043397640) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 1153022669609173012) (lf 4764803079)) (node (lf 130304812884133) (lf 117657408553000) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 7822338316140471222316) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68727597867123) (lf 1130538757407031332) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171471) (lf 878307490923020316) (lf 1153052356557783062) (lf 1171471)) (node (lf 9002857885867424759972) (lf 963882480107700300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 9150548936441364922432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 138002668585030) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 918828892922937388) (lf 1044926379994955814) (lf 14429642899)) (node (lf 2056363) (lf 9298023790048298139676) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1130531058946473992) (lf 1876131) (lf 1876131)) (node (lf 141304224555201) (lf 1108019659154571380) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 29140078370853) (lf 116561319460942) (lf 1044949469739221062) (lf 29140078370853)) (node (lf 125908377247941) (lf 954862082686615592) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040960235) (lf 1130485979774369812) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 1153022669072302092) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188989884648439812) (lf 107212988088350) (lf 6789140491931134230550) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 1135001673762045996) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223439) (lf 8265060175009817395246) (lf 6510223439) (lf 6510223439)) (node (lf 134706483601589) (lf 1130533259983028262) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724190736521) (lf 1134992876326379548) (lf 8560118002699601379364) (lf 79724190736521)) (node (lf 135801968418983) (lf 1008923973939626070) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498056) (lf 9371909869724328706120) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956300009) (lf 138002668650576) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1515669) (lf 95668451000366) (lf 882806686732550200) (lf 1515669)) (node (lf 12684992669) (lf 918821190502776862) (lf 12684992669) (lf 12684992669)) (node (lf 7852630117) (lf 738675560435449868) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 8707601867903835865096) (lf 3318163) (lf 3318163))) (node (node (lf 88858040197222780681601030) (lf 1008923977362178134) (lf 1108019656671526982) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 954873077803057192) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900154029) (lf 1062934734143586324) (lf 130307900154029) (lf 130307900154029)) (node (lf 3227973) (lf 9076473702282449567758) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 738668408912248846) (lf 90119)) (node (lf 127005875364007) (lf 1117015860944044099) (lf 1071971067906162768) (lf 127005875364007)) (node (lf 57730333745223) (lf 1144024264971190312) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135037413930598604) (lf 1130538756333289492) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731907719) (lf 94568939913260) (lf 8560027923010472411158) (lf 9731907719)) (node (lf 1071961176664260750) (lf 918829991159496750) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396644407632502292552) (lf 8265096203806836424750) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136905641205941) (lf 1107976778201088038) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14026940559) (lf 774708756708950046) (lf 7674728330355460833316) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 1135030261064368224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 8265105227498765598796) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 1071971070926241872) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1302683) (lf 900818892459933748) (lf 101160975908920) (lf 1302683)) (node (lf 4362592303) (lf 783713201815928862) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 1130504670935449612) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 747672310840082440) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3342681) (lf 1153035863346249742) (lf 1597587)) (node (lf 57727112241161) (lf 963856091828633628) (lf 1108013059601662040) (lf 57727112241161)) (node (lf 128107132035209) (lf 1117015860944044072) (lf 128107132035209) (lf 128107132035209)) (node (lf 139654017663206) (lf 1062934734277804054) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7453250302387237781643) (lf 13087408206) (lf 8707691947592964833302) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 900819990696493110) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 1116991671688085556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440148023) (lf 1071957876786708536) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46731190509587) (lf 100066497314856) (lf 9002947946860493013028) (lf 46731190509587)) (node (lf 11511308769138242404404) (lf 918820090991149084) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1024029) (lf 9372062998708729348180) (lf 1024029) (lf 1024029)) (node (lf 1153060609606975676) (lf 138005219033176) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191210140077751713934) (lf 1135012667535679552) (lf 140749837107256) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 9298275992726942973982) (lf 17114325151) (lf 17114325151)) (node (lf 7449927751) (lf 1107970729880502284) (lf 7449927751) (lf 7449927751)) (node (lf 3211543) (lf 1153029265873731592) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 3195253) (lf 7674584206371291693076) (lf 13221568645)) (node (lf 15772000427) (lf 1116979578671136798) (lf 1153056760375722092) (lf 15772000427)) (node (lf 114912724082885) (lf 7379562415175108132908) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657385143260479568) (lf 90170356072484) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 112711552868493) (lf 107212853018652) (lf 1044917583902081046) (lf 112711552868493)) (node (lf 99517816152213) (lf 1135012668878323776) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 7896107289032050409536) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805995245751) (lf 1062957274601717828) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117110136348821) (lf 123158389325864) (lf 828753595599355942) (lf 117110136348821)) (node (lf 1548459) (lf 8264925057125391384604) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 828747552714588168) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 1130537662727225452) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1843345) (lf 112161125417036) (lf 1153035866970128452) (lf 1843345)) (node (lf 46734412128261) (lf 864786790262095912) (lf 46734412128261) (lf 46734412128261)) (node (lf 108807751456828358694338600) (lf 85221681332238) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162407) (lf 1153055654153191432) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 140747421040660) (lf 4764917767)) (node (lf 1062952877763674252) (lf 783720902826508332) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028331806735) (lf 9298113870836938735660) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528305913909) (lf 882796796832153638) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9961593105863866925062) (lf 85767142006812) (lf 747687702794911780) (lf 9961593105863866925062)) (node (lf 1499191) (lf 116557896908878) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 918844280381472840) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440295481) (lf 129752774836294) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429905047) (lf 954870334929666092) (lf 8781587019075087368230) (lf 14429905047)) (node (lf 8389140541) (lf 8265060165114212745244) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 1098963530357309448) (lf 1990891) (lf 1990891)) (node (lf 1157564759124213952) (lf 140754334695542) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88255274414894044026257412) (lf 963886874261880899) (lf 127550328864838) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 918834384642424872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 828747553519894548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440955) (lf 1044912086343794700) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 8781388847497343172622) (lf 1106053)) (node (lf 1035923583015338118) (lf 1144052856904466556) (lf 8707908152260916215888) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 1117004865827602472) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298226494919463764140) (lf 1130493676490096662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 110510650499205) (lf 107214061830190) (lf 9076536757075279380502) (lf 110510650499205)) (node (lf 4362461229) (lf 1008901983707070510) (lf 4362461229) (lf 4362461229)) (node (lf 123709085524113) (lf 7822239241346715402292) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664330421) (lf 882806692436803640) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14026940553) (lf 963877533244899358) (lf 936838887815823396) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 1144052853481914492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 9371954907919625748556) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933496) (lf 1107999867945271376) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1946329101) (lf 1008906378532118582) (lf 1107986671322316856) (lf 1946329101)) (node (lf 4228309023) (lf 7379517371482252951582) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 936833944040112140) (lf 15638241445) (lf 15638241445)) (node (lf 3260681) (lf 7231952413996934955016) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 9076861011850404134926) (lf 1409359877)) (node (lf 31338833158153) (lf 1144000076923781148) (lf 1108015258624950360) (lf 31338833158153)) (node (lf 127556839309448) (lf 1144050653250650152) (lf 127556839309448) (lf 127556839309448)) (node (lf 139654017630382) (lf 1130537656955863062) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 42334217805837) (lf 117660831580246) (lf 882787996242837526) (lf 42334217805837)) (node (lf 16308920467) (lf 963870385479794742) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610133) (lf 9298167918430513791028) (lf 64327403610133) (lf 64327403610133)) (node (lf 113038991888536552793096246) (lf 1107986673805738040) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10537312403) (lf 109962102112296) (lf 1062939679261392932) (lf 10537312403)) (node (lf 12416639157) (lf 1008892084880736284) (lf 12416639157) (lf 12416639157)) (node (lf 17114587351) (lf 9372063005305799114848) (lf 17114587351) (lf 17114587351)) (node (lf 210015244697710) (lf 1130533264412213352) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 15100797085) (lf 918844288233209928) (lf 1153049060304551992) (lf 15100797085)) (node (lf 12953559225) (lf 864785690750451752) (lf 12953559225) (lf 12953559225)) (node (lf 6912794663) (lf 698140415144149006) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 140746615734280) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3277175) (lf 747678906701889556) (lf 11074183301)) (node (lf 1417261) (lf 98965710602280) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 9298023798844391161900) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662547) (lf 1062939682415673380) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552966797) (lf 783712101566103580) (lf 1107967979624792086) (lf 112711552966797)) (node (lf 101716973625493) (lf 954873081829687368) (lf 101716973625493) (lf 101716973625493)) (node (lf 1540295949653041222) (lf 7822338327135587500096) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 135805189939383) (lf 1098986071620747332) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47830836371475) (lf 139651063988264) (lf 8707691956389057855526) (lf 47830836371475)) (node (lf 1564843) (lf 7379562406379015110684) (lf 1564843) (lf 1564843)) (node (lf 942183) (lf 85221278531592) (lf 942183) (lf 942183)) (node (lf 141304359002337) (lf 140754334613612) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 303139) (lf 963882476215304259) (lf 140750642413636) (lf 303139)) (node (lf 97926681115941660810297348) (lf 954858784151683112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355080093924) (lf 1071941932995690510) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309863) (lf 6125057699778824273932) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 1071938082557329428) (lf 11208302727)) (node (lf 3154436111) (lf 900814493138354220) (lf 3154436111) (lf 3154436111)) (node (lf 1504262754050629646) (lf 8264961095818015064110) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 112434528969722038816768052) (lf 936839992360697894) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 96217938911367) (lf 963856087936163868) (lf 8707610890496253411364) (lf 96217938911367)) (node (lf 65424633159703) (lf 138548129792078) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882121) (lf 1117002666804363336) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305946681) (lf 134150821412934) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1237141) (lf 1116987276527599660) (lf 140748629147686) (lf 1237141)) (node (lf 12953559221) (lf 9298113862040845713436) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 140747891343368) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682631049378) (lf 1117009263874179139) (lf 1071984262045827142) (lf 1026919682631049378)) (node (lf 98530627489893313900199942) (lf 1116992771199516712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68726792478765) (lf 85222083837972) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408193) (lf 140746884317196) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1153012773601722382) (lf 1597573)) (node (lf 31338833174565) (lf 783712106733486108) (lf 1153049061915164752) (lf 31338833174565)) (node (lf 57729259970569) (lf 123151745400872) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735143) (lf 1130504671606538262) (lf 8523735143) (lf 8523735143))) (node (node (lf 1138699) (lf 105564056191040) (lf 7674593214670058078230) (lf 1138699)) (node (lf 4362444841) (lf 864790094165835828) (lf 4362444841) (lf 4362444841)) (node (lf 123159329702032) (lf 9298023803242437673012) (lf 123159329702032) (lf 123159329702032)) (node (lf 9298276040563618382004) (lf 936849887965347896) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10134659219) (lf 94568939094056) (lf 1071946878650204196) (lf 10134659219)) (node (lf 66524279136309) (lf 7822131141761518780444) (lf 66524279136309) (lf 66524279136309)) (node (lf 794701) (lf 1008923970718318670) (lf 794701) (lf 794701)) (node (lf 2089211) (lf 127553751547992) (lf 2089211) (lf 2089211))) (node (node (lf 846763051944411276) (lf 918839888039215168) (lf 8781587028970692018232) (lf 846763051944411276)) (node (lf 8523341855) (lf 8265006123018195828766) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 1044920335097200652) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 8560117987306438590472) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 675621312663830548) (lf 2483134469)) (node (lf 7046897705) (lf 810734804009386014) (lf 140753863868504) (lf 7046897705)) (node (lf 13758980235) (lf 7822203208151649861676) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 747687708499165220) (lf 909421) (lf 909421))) (node (node (lf 112709673787531) (lf 136352529252472) (lf 1044917583901933590) (lf 112709673787531)) (node (lf 29140480991253) (lf 1144014370574942262) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 9150449851752004452406) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672231) (lf 107762541969476) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10537312389) (lf 112161125400616) (lf 8707908128071660404772) (lf 10537312389)) (node (lf 12953526453) (lf 6715389547731715719196) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 1130481580922486792) (lf 1843297) (lf 1843297)) (node (lf 141304358953199) (lf 1130537662458789992) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12953313425) (lf 954873085252239432) (lf 1153052358839484472) (lf 12953313425)) (node (lf 565315) (lf 954857684640038952) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 1130494775464869902) (lf 16577847527) (lf 16577847527)) (node (lf 3490079) (lf 1044909887320686600) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3506553) (lf 828743701202665492) (lf 1006706695)) (node (lf 59926403915789) (lf 112159850332200) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 7896107278036934131756) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 1098968479434702884) (lf 16309182643) (lf 16309182643))) (node (node (lf 7527046286980976582794) (lf 878301993364799516) (lf 1153049058022850582) (lf 7527046286980976582794)) (node (lf 134702859460773) (lf 1144024266179592264) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164759) (lf 7896161332227578953792) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150697582724241866934) (lf 140750642962500) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10256777031044682629126) (lf 819749701120606252) (lf 882796792335859750) (lf 10256777031044682629126)) (node (lf 1466523) (lf 7896071240443822080028) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 85221278679048) (lf 1925349) (lf 1925349)) (node (lf 141304358772929) (lf 1130538762373087342) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1400995) (lf 1135019269370642508) (lf 1153055658179723332) (lf 1400995)) (node (lf 112713432342661) (lf 864790088797028392) (lf 112713432342661) (lf 112713432342661)) (node (lf 136355080077512) (lf 1130538755930636302) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391797) (lf 8560027917512914272268) (lf 3391797) (lf 3391797)))) (node (node (node (lf 747680011046158471) (lf 85771571191836) (lf 1153049057888632852) (lf 747680011046158471)) (node (lf 96218744414351) (lf 963864887921655852) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465229) (lf 7896107279136445759534) (lf 5436465229) (lf 5436465229)) (node (lf 136905641320629) (lf 1044926383417786406) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 783713206245908618) (lf 1116978477548462108) (lf 828752496087728164) (lf 783713206245908618)) (node (lf 101717107859607) (lf 1117009265485086804) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584173128) (lf 9298113886230101524552) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 141303956300021) (lf 17181139014) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1515671) (lf 864786796906020910) (lf 9076861025044543668262) (lf 1515671)) (node (lf 12685058221) (lf 9372080982320913285148) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 698139315498287116) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 7674584199774221926408) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 1144030862041055299) (lf 1108015258624950342) (lf 1368103)) (node (lf 1646665) (lf 1116998268757737512) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 137998642118676) (lf 68726792233005) (lf 68726792233005)) (node (lf 3547567) (lf 675618014128947214) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 78071231725582) (lf 1597575)) (node (lf 2751782921) (lf 900805697045331996) (lf 1153052360450097232) (lf 2751782921)) (node (lf 57730333745161) (lf 1135023662652096552) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076637231) (lf 936833944711200790) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 13624254603) (lf 109964250185800) (lf 828744799506333718) (lf 13624254603)) (node (lf 1369129474180087848) (lf 1116991673299042356) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14295916691) (lf 9150485879449511854132) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 1044936279022436408) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 107214061027368) (lf 936838888352776228) (lf 14161207443)) (node (lf 35737953542185) (lf 810733698323644444) (lf 35737953542185) (lf 35737953542185)) (node (lf 1024085) (lf 9371909876321398472788) (lf 1024085) (lf 1024085)) (node (lf 141304224719085) (lf 130852286480472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671546511) (lf 963877535526600768) (lf 1044936275599753272) (lf 10671546511)) (node (lf 12819292335) (lf 1144001175227056158) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 1071941932861472780) (lf 7449944167) (lf 7449944167)) (node (lf 3244303) (lf 7674728314962298044424) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 1153003977911222292) (lf 4630814725)) (node (lf 3154485291) (lf 86871082909726) (lf 1153055660595642472) (lf 3154485291)) (node (lf 59928820162629) (lf 7527082324569524437036) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315726417) (lf 882795697320525860) (lf 7315726417) (lf 7315726417))) (node (node (lf 95117487743109) (lf 139647641436227) (lf 936831191771381782) (lf 95117487743109)) (node (lf 64324987297813) (lf 954868683783176256) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154714497172) (lf 9150593966940080570422) (lf 134154714497172) (lf 134154714497172)) (node (lf 136905775440055) (lf 107762542116932) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14295408773) (lf 116561319460904) (lf 1153049058962374692) (lf 14295408773)) (node (lf 1116998273120780468) (lf 9150359765465805717532) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101321425) (lf 738675560167014408) (lf 15101321425) (lf 15101321425)) (node (lf 141304358887615) (lf 140754334580840) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12953297041) (lf 1117002671837872200) (lf 1044942872669372484) (lf 12953297041)) (node (lf 1728707) (lf 1135001672419213352) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 85221681184782) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 140746615881736) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 882786896731209748) (lf 1543626759)) (node (lf 130303739076749) (lf 123154966773800) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 8265060173910305767468) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727329415253) (lf 140748495478820) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 25840603750411) (lf 900805692213452828) (lf 9076897045045469675542) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 1008918476381487180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254360342678) (lf 9150593972437638709312) (lf 135254360342678) (lf 135254360342678)) (node (lf 66528440393833) (lf 10402594886) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10671546503) (lf 918841537910636588) (lf 1098969576328708134) (lf 10671546503)) (node (lf 9224227824150015983770) (lf 7527172387765978988572) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 1062934733338279944) (lf 1925351) (lf 1925351)) (node (lf 141303956119745) (lf 1130538762775740532) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88253503491431971867082756) (lf 117660831105102) (lf 1062963868517138502) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 1008905279020367912) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726091) (lf 738675560972320788) (lf 15906726091) (lf 15906726091)) (node (lf 3178809) (lf 882782497476739084) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9740205152082650513412) (lf 9664004131) (lf 7231862349700968775702) (lf 9740205152082650513412)) (node (lf 131404458745999) (lf 1144008873016803372) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395977) (lf 954858784151945262) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104933028069) (lf 1071947981182058534) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956877) (lf 1135014318951071772) (lf 8707691955289546227748) (lf 9731956877)) (node (lf 135801968418967) (lf 1117010364996714582) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691900407449987481672) (lf 9150593976835685220424) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 141303956299961) (lf 1044949473161969744) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12416360585) (lf 107214061289518) (lf 882806687940509752) (lf 12416360585)) (node (lf 16980091053) (lf 7084324430306089467934) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 1130493675819008012) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 1153011673687425032) (lf 3326211) (lf 3326211))) (node (node (lf 88859811084653856798556166) (lf 1117010363385823299) (lf 140753863868486) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 963880277192015912) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590605) (lf 1130533258775068692) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260741) (lf 1153003977508569102) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p38193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c3f5880f277a44a42da81d52776420c1818210a77b0ee42d584c707e54eee887805d223e020c3c987eb104e13249dcc4fb0a2a13f29dbc2e704214ed60288182a7671bf4895537385d21bb415e92f326e54ec694c8806a75f20a43e753ad8a061162318c5b70db6159c31853ab8b8e4ea69828836a74f00bc0b79046a74b09c40ff53a38c124e862b38692a73f0edc2c184ab079d4e7699a83f28f4321643c480828227169c02e878b0f26216c3f587a1101e0fc42349009033e05b40b78113208e12bc01782bd02594e6e39b912a89c31b4c311857089bf137c28084e0a733126c26e53978c9a165c2b8539582f6411a9c9c4ad079d4e461db806707fa13349c7d385271b4e1c0ac47f587761fd29c5c2ef26e54e261dc83f302ae4e1e172880aa70b16ac26683f2a7074d7402e9381907a0204186c8290f210c2e185834d06194dfe2c587070ba54df602f809900194bde0e792f6a6f71a4c1548610a6e707449b9537984da03e2426c7cb0f3f21343cf537783a2088c0ff9375a64602029b9c5a500ca08029b8c64d0df61b5a9b7c1d1022a0ba4100936d82b24dae3e682e590821ea2170c2e5068a0b829b4c3970e624d9e92b819aa6cb14c426e5363827612fa9b0c42125a716342e6469d8d764b4a34bc1d3009607b2308c69d0ab21a5a306c6110aae18329afc48908c14d762d185c6a6b71bdc89553598c9a1a529abc64d0b2e1a529aac39f0609484e2b78028a41348249aa921324054d569049194a4271bbc909483fa40e480c319920484af1fac41f41e3839e00dc12b81e2a4134d5490486ed23254d5637886eb23314d4e3269346a6a3051c16f534f813603c29a6c09b01a91b6608b809b00511b5636a85610db1084e2dd8212a6970e6c952534990de1fa61a087f70fd1215643487dd90aa1f729a3c5b70e6e1b4a9a2c6d30da20c0c26d534385f6136a9a0c09b01a54cfe0c5818501a54cf624e8658a677201c423c85b108d4ce604d80f2a66f075c1228028a66b4c44041531580ba4c52999c2eb04014cc6136862aa65f00742b8532d8b5e0fc61dc83f0a6570ee403483f290931f044208848a6530a941af532786920d6c130532583aa16e42b853238c5a1e22990c3490a254c7e1378a88a63b4c74550866315354c76332866715f14c6e03f87bd8f7a4c6642d878a8fa721343e953178c5a20da40ad30510294c561dc83f1262701fc988c80510b21e22965c01b25954c3e75682b91c094c362d885cea6172ca423e8b2ea61300343dd88590ed9214e0e7929703cd1e0e3c18852879b0edc1e6530787720fb2982c85910094c0e288845aa6030bac5f252ff839e078a97ec2810c554bee2d885cc8c9f1c6432752f9876e15e420783cc8c9f193c28952f7857215ec01d81e4a5eb15e420985c6a5e70ca43e388590fbd4bc6347872681b714cc1d3874881af035c00880daa5df0f4c22d52ed8e2e14bc3668746a5d70e4c071819c8eaf1a2c33c85708e531c5c1ce852b0eae1d1c2db83750e52177497052e78a564b9a974c7150d021caa973c7170eae4b961ce8748a5c7134c40c87b2a5c31c5439387290c9a16442b852df83a601142cc82d103e51dce00687730ee14b7638b86b10e8e140432c52b790c620aa005c00b00024ada96dc3a50e954b662c683e0a5af163c2e842f783aa0bdc10852d58af6078a969c3a10e8912de25b8512a5a314dc0e652cf8b6a0842966c58b0b9d4b2e01080f2a5930ab41af5215854a0c1a8cdd21523264654372919aa42b4b2490186e924294b2637886e72415208e95c87e08ef31de441184fa908b0614422474b8e2e1d2a963c8410fc54b161dd81d300a600a216bc2c905ae0d7a948c00900024a42961c85b0f41212e1b781cc8efb1df44254dd19ba2373c28952c1a57220e295fc59b00a60f9295ec82910014a46096929109f54aee41092b990b61ef23e2c19f01ed1e063c087c4814f062c05352b789f64a4c1e752b590764ace4208822a563028c07952a9857a32aa422c5130696065a3d8d2a90f6111b623687b58f0a1ed2409c84510254abe2ee8626a55b16ec10852ab83aa084a954c86510554a9e099813f00514a961218286a547122422d52a18ffa1e6642687989023219440847a390821e8a94fc64d0d254a4694887a0a53b0dec94dc7150e514a6642d87fa8f0b1e14409481b905e206a40cc78310314a5e40088290f854a5627d92938ff64a4642d88208e8b1c5c3a2528f8ff6216c41c528d830e062c079528b8bba1822944c2430505175e2d985cc8bab17542aa85d6a50f15842b38626a50b15542ab8626a50716dc369528182920f7c26148438f0a210a93fc6190e5d49f6187927b86aa0a2a93cc1d703b20d7a93bc24304cd49d621b8512a4e71c541bf86050e5549c60358095002203ca419c38510651ebe42f87ae8faf1fbc42f87d6a4df0ef41df8512a4db03340f48268a4d70f7c0145269854a499e121837706bd20ce15082f28feb165c1f3462f8f7618b642c87c681f318b42af862e81ef03dc00c80f88f0f1e1c3fa476f8ede20cc2a94845908a21aa932c49b097d498e03580f2a4c31fb492fc8650f61497630c925b872e1ccc92cc19d24af21b43dbc82f0f6d218e4328862a4ab0ddc131525390c621943f6525194f602bc570524f8712066a926c43508b1492e2f3835b0a25) (ReplayFast.packedGroup 6 0x411c0179009843e02020abc83500aa01d4039910f21063ddc804911f09924f44017811502ae01f241ad10f106a01bc036805521d216bc87c90830772500a967c4c9259d2e362c480848f4b0af4259812c8ee3169c23483f082af1e2442c87a50f261fac407878b10b61dc41dc83f302ae0fbc2a880e1001920d67bb90f9221e015441a807500e2057c0b2816321d2088c88f8fd322524ecc87c8f770446402488f8fd3225216cc36b864d224e1bbc0b791270b5e43e4111904705c200bc15e8b8d26ee038c98a53cf8ace18aa967c3b9259d4e3e26682ed271d20d688790831eee43e402a911f106a44a49d9910f1eee4f3c87485b527cd4b3e11192ce906b0bb441a53cf844616bc3d052cf8b5e4fe43fdc2e927351dfe1db87fa84231b04185411382263ddc890877f279e0842428c1d5259d08460ba82108ff712b401e84fb1042209442d88290ff621441e785490d5d3f4e03493ea8423443c8418fd3223e132487c8425220e019c36e821121d20ba4a0842119fa6443c841911f0992109488385c900ce1b740ea821105ce50469ca940b822a12b40ac84fb0f5b1eb43f588269fa7420c8878fd321d243e417485af00ce0ee488f84c907e6202c42087a902b204549ca4fd38b6a07541089083221e447c264937d15a2420c2da81d504220b9c7e9537d8d82137a7e9c067077205ec0848103223e411c7e990090992045401a81590f4e1ea442d88410ee2202c9be855107e54b4e0c08f768eff44840898f7703024b4a3bdc5af00d207441dc809904de4df43bf877b0ee21fac414885b101e1f3c3ce83f30406054c07243e787760f9a9fcd3af07e54b4e87c92d30ae64fe488f93d321d2502c10e93f6a81f0fc4a06c0e70f3e2022a05c6e9280e44a29fcd0f90ba616d49fc90e8a5a74b4c9fe54098aae18aaa03c5b30b9d5016284850309b14fe610e93f8a5a743e488783b900ce4b4c87485af28070ba488f84c907e6203441487cf043a4e6aa00d355073e4ffe1aa8280a5a7443c03383b903aa16d49698211220e0b9c88f84c927ea4e529fec17521054fe69fc8c03223e44a437785b3224e162c2e953fb868e0a029fccc030dd2447a9fbc09314c14b4e2da842525a54fd601e84ad022a0f3c9f9c1590ff24fc642c87a4a7df15342a393ed85d208022a5c3bb009a152a9f5d3bd275e16b60e885aca7d31fec256885b104213fa9f3c5cf0baa163421553e5822a05629efc19f01e54f6e2b1856500514f5e1dc82ef270a4e6c9d7d3af10194f563fd885b273b1e2c040454b88ae0f92226c44d0a25068e0d180f282274484089854b273a152c9ef857327a716d42e747c78f8e4efe42c87890105152e88793bf2766152a9e3c62727831ac42b8533380ba4ef22bec2fd06020d7a2a5c57d221e152c9e090e900ba020c2a685470f2220a43e781ff04da4cca9e0c1d5223e443c02e93da8a97443c2a5857d8b664f022a5c05d224615f4893911f01061e4c3f5880f277a44a4326854b0a8e1e4c3c887eb1052203c3e783f3278e131426493d721d1044e89093d5022520d62d593d28aa7216c41a855290030754108477d8efa20029f1c78b00f94f8698c807ca73b08d49ce53d5a21e08d487c93d527bf087c87453d380ba0ee426493d307e54f5602e83b903aa16d417b821121060b9c17c9129270a13349e9c8051016216442087890f5201f40028158a74f008406c539da79e43e2999c2710d5644922d6c5ad266502162ee860a8107020c00080848c930be41084631876e00cc1e741138c62448488783b900ba4f4c87481d10b5e19249e085b30e021be487c91270f42420c04187930f221fac414880f0f9e0fcc9cd81ff098a0b9c136911f0d56044c89246ab8bba18aa324d10f0b5e01741dc93a721f219240179047223e4e7426493d48c9316bc0e8805d077201fc98a878b0f261e4442d87eb105220d440787cf07e64e6c0ff826d0c9244a435585530bb2187c89293c58b6218aa324c5af03a207fc13683b90c914e9e88785af00ba1e8484193a70b5e074402e83b900fe4c543c587930f22216c3f58829106a203c3e7939b03fe0bac13693c4a7a744849ef910f00ba447c04187930fd6203c9de93d2a7bf44842da863127bb16242e753db81061e4c3f5880f04224ef489483b90b120c0c84184c907e6169c9869124a78b44a4324c5b3278e159c32485530c3e4f129d0d3a10c0d4f66326871f0d254f5e36b830321054f560b99082a7a74ecc89453d182fa411a9e7c70922554c6698c87faa79b06540a553c980664e7a318c63122414f163159124a73707442d78200a66b16d417b47a183a20ba410087a10f8d18c6887805d2246447c31893c921f24e6c87481d50b6a084417c9334a737447c887805d077216bc9e093c5279243e417d85b30dba01749cd8082a79709bc0ff53c98dba1ba43779129224e16cc96653c7877207442d7820107e60b9c26286d6a78b420c264939ca78709b407d539b8b5e07441dc878b0f261e4442d87eb105220d440787cf07e607fc262826d27361b5a9e0d10f277f447c02e9335a2524cd49de53bb901a4ebc0ff4631a21e4eec87485af03a2447c02e83b901061e4c3c887eb1052203c3e793bd07e608040ff9129098a0b9c13682710c614e6e2b386490c56154c2ed91248c6344949cd8630a777443c02e911f0106)) (q (ReplayFast.packedGroup 6 0x1324a1390faa8530604a148bfaa89b1914843544b88ce119488b4b9989721fd25c7cb7b171e0c745cc4be982262fa48038401201551060bd84be97d351045f485b528212fa6a20858d02ea06045f494478b6217425f4c113288e16345f494458b6617425f4d44506162fa2a23d447287a1004a24c21d21d52fa6a24840108ca44cc87582ef17d1512688b91112236119c2658c14a59f04549675447a1ee100487d5445a10a10048405443886e029a722ce431c8a144a93ec39f24f951069c28112a87f16242e8543da1ce087487b5429a85243daa1dc06104de16940ff54398c8a18f489c5437a65a50d69d7939aa5f3110497c5433a76e402c87594318b5e09bca17d3bb265950b62c983e4a85716c42ea85d10ea64a12a14c2372225509e11b912ca84b50842d7826f2775508e94386d0a7fb4a1c7bb53ef8b624aba808c3e70b2e40429ebc2e70db54f2e2328463201d2136073884d03fd4e169c29111080644b29dfc063284216bc137821d2777203c3e881fea75708dc10e90eca72f16e4107538fa71e44441fc9108a71f10342009104a713191488953858832100488953838de2420a270c5b709c14d162dd934482af087c0ab537780ce4e229b6c05b26ed4bc620593828f43088c3d045ad8b4a16b2973c5a727754b5602d93fca59f01a49b6524b80d24b3a892c71b249521961dd93aa90bf101c892485b80ae4efa42cc05b2795213e03293ee90830eec9cb483380d24f5a417c3b927091fee03487fa905b073c96a48298e2a4bc2394c72925cd07860e781e083cf073c0f341df839e077a0f2c1cf03c90f261db83c887970edc1e543d1876e0f42412c3131065080e0e8820287e70ee41f941ff83a207fa1f7c3b907dd0fd61dc83f4900b104c9c747f78dee20123dcc7f70f71205e417882c8fd720bc40b47938fd61e4a406c82910491f9e414880c8f5720a43d5477790be1dda3ecc8650fb11f96420884e8f2f216c3cb476d90b21db21a0c7e706811dde3f28340801b1ddc00647758eea00323b6c76d00194e8e38f8591274550862d78069283b11941f8477180c61dc29cdc06927354cce2049332a67b1c6499e41e38b02078a996c06926594bde11892f6a5cb1c5c97252d987764b629f6c5b525ad048e0c481228cb31c6432c47438e2e1d0a3a3c7170e8d1d2638b8748841f0754107420d83aa083221dc3bd0875065e0c2819683eb074c0fa41f383a607ca0f7c1d303dd07c60e981f08417075410543e387760f8a1f4c3bb07d1179e38d85e68e4f1c5439347258e2a1c92391c7150e450ac60ec82b0894f0efc25341ed83a607b20d3c187034d1cae38a872a87cb0eec1f243e187760f82956c07525594cd603a9334a5db0e8497640db8e2e036a95fc3bb257d4ede031806920014eae22983e487db168c1dc93ab07d94a3e24d84d882271e440ba8112a21f1e6c3fc47c582061f12841c413251d08062d281d1283a0802089d0830226019c887426ba58604b2132c265068e09aa9c9c0df02a94e462099392a71f00f49c9536fa7620fc22a5c5930a9549a61cf9268a25301bc32447d18fd61f4288fc7370da943e611293ec82271e440bd8112a1d310dc22e4f778b6e3dda089c11303021e42823c11527211ea629792da8227411c089910f0b4643e488f87a921d20894a10936e8f53443c08990f9223e101c82385a307721e440ea806f2842420c08a84c9271e0fcc894880b0b7621043d493b727c950860ba8790a6df420c264936ea83f16dc2ee8570a51f00f497a928f27254dce11293728b5b089437385ad283b4c5c2e352ad83aa0c0c956538f87724e3aa0dc773100d1eb63d68158a833075417c85bb041919260ea8648a7270edc2bc9392a82f06640e6535b87724d6a9b8c5bb05f24dc2a0ac4b3079f0edc1e7541383a208029f6c1d10b4a4fb29ecc37b06bd4eee0e8877104ea4eea895c5b70d553dde39b86d0842701d40ea8303042520162c893d88f233ddc88f8791098a2014887512780a200a241ac059224620d49f248058226107c1dc85a300ba20141f951258aee1bac9ae5123805e02023c8c1131eee447c20f82390b7e443c21885a300ba449c89590e903a22ffc26391292826411c01780810f2220a43e781ff04e244942db9122a2570174089841f100a4ef4895541380ba044c2d183b9083e05cc402908326b713241f951279eee443c089911f0b7e10c420f823921f21bc46018bff0992131c841912902de411c01793830aee4d6c89353a583a24e929dfc5a5279519262dd8648a25744a42dd91238226190431d912322564494969c5dd0e6e189a890c5dd0e3e181a12bc2570f252016089840b04724efc402510780ca4dba3f1d4090ba1044e88781130fc6447c20492d28fc7443c8908113223e10247bb90f9220e16d43f190e8a20f044c88f83fb220e44841fb94118b1a1742a01c583096619ba9fec22325e70bac97985ac8f3721643cd5395804203ea9b6c2ef099a4db49cd47e3a7fa08742d7806909924dbc9ca41fd83fa1f8a41ac7a903fb21043c7415783a209bc041932303f9044e0899121106a06040ab53f9822a4fae256803d02594f9e25784fa82af44840ab8112a7a30ddc17153cb83a2087c9e553b38c9a1b420abc83502ee055c874883500aa420c7bb910f0b5e0ee488f84c907e6201442c878902fa) (q (ReplayFast.packedGroup 6 0x26402f8f4b1e924aac8a0887f247a4e248fb877b22ed21fe11b888327ea21fc3b653f58ff24e448e986450846486a9c4c5b50b1e4d6e400820f03e649a40f853098b3607ca806d08d0302436408a809900be48bc8d992ab2282011404a806f23ee45dc10e900ca55700d405481db039e08a412882b904ca222489ed30903bd44ce0238423012944c62cd81f0a22f41fc26487798ef2202a88ac115013200d41dc941b20fd44260bc90d8a11b05ec83c508b8f461f02809c047084a0252807c31106160ba45f5500d8b5e06040ba817b236643646779078a01705d486c50078c8a486a3edc18123651dde2d2822703fd0ade3c58789257218b40f292ff03fe504c1b482b7047e0e343bb87db05e5401602d82272245400e39b93fc9feb16bc034827108c650ba7f9c03d289d3f5e57f8b0509ca2bda7e8c27d0b724aaa7e5c27d272d3f267e584c91fa113f67eb90071fae3f2427e83f72016401480785a702ea3fd403384c920fe202c172806f02f606047f9900327ca0b9c17688010b76404a802d00b077201bc1fb85b910020b9c0bd81751fe63fd403384c927ca0b94405907f0a8e168c9fa900d084a401283fc06726b541f633985708eff1ba43bf50438c964e7c35787e50ffd4046264907c9faf13f41fb8fd7084a3f2403785b510020b9c0bd81752022044c23280632086024c845907f15d2132426691330c8644bc89a86fd277d41fe84290330c8612b48449091277e1bf43818fcb09862bca821d07f20864424a2a508b82264044232817502f613f40498fd707ee2ba4845863d2261422e23284c9211644544039299211944567e586fd2121442688484c920fd40460ba817b09fa3f247eb806f084a4444840805f208a44142da880105ce0fdc08986430c7a445488b911d277e1b7437e90112815443e04c8441221d44e61cc83b49faf4e24031811308ca3f2403784fd07ee50f4896944b02123f5c04c940d227216e4107880104da039c3cf880907de4ef4264913d0606421aa06c0630ee209cca06544ba87a512c896545599da0fbaa25c1132712119457484c902ea421aa1ec645022550ce15282daa84b16ec1075389a712044aa11c2ad267950061258570a7ef048c014508b80c61dc41f784c921154e4e25c83e8a00340448404fc99f92402c7e481751fea400427e90070b5e4edc1fb84c907e6203c3e8940126df08743fd52a1843a3f4a88dc5b7284543d634484baa08315fc04c803904aa02cc95083cc9fab4a149864fc989fa0fdc0898093030205d488d84651faa3f24a1290ea9f9313f41fb81752236060408984651faa0ee40bd8fc9084a024c2d7942121ea4dbc403880b101e4a6417292b30fa24e4c264904128aa514a820c21d2081446e27e8113030205d47e4809307ee50f487390f72102444488d82e9223a512c37e93f69f93024c1fb89b1271211947e49433099229729dfc5b127b943d69df90f4a0f7132483d539380c207440c0817502f643ec842904905d2045401e820327261dcaa2ac6dd15d242362648fcb206616cc84685cea8a712b427d544f895a0f2aa26c58b0b661be42e7544b86164044557544987420d7aa14d2b31015509e94386daa84b132457454018302400a87cc06521f106360c681cca7d34fa4402511b8226018488d94252221446e089826f276643dc37786e92232446c88e8ce91eee1ceca25828915114ece0309424a23f1bfc88f511b80c2509488d4f778c9a1bdc7bb53ab8bba2102887c0e7221e0f2a9c7c5770dda171a97cc03925f14e1e2c183cea6df018ca184fc9a10211947e44be984de07fa568c047154f16341f2484d84de21322e9c5b30e02174a27ecbe909fa01040ba8aa71fea402c80384c900ce05ec08481811fe633ac801900105d216bc9f2938707e52a9e5f484fd008205d40898109030233ac55384651faa4dbc568944921f54dbe2328ad1286542362c6858b20fe4234847c03d273d2a9e87b908121ce0ba41378aa728022a127eac06320fa41ec10e943095a313245684fd1899a44ca7e5d085098e423a7e4d07b00c242048438221286133be264910699db202c17293e497d3044c5f4938e98d732040a98c6a99d701bc04a4ce98b661be49d949b583aa16e440080290556048a4d8d3ab21fa088487247758a8e0f3227ec4fd02ea044c9c787751f9240147fa900b0882401c2648ce902f63fcc2568ced19e51dd608984fd271e05d47e5817b19d6017c4da911122123f5482483b908ca00e404c8441022a26c45668775038a1e64a278cc2936b017c089944d220a3f4482283b7007202642208115095a0f2c3fc876d135a26d4676c4bd0a12116a675d08108ca33ac5668cef038e33b27e5c11309fa4e3c0ba8fcb26de509c888536f830205eca26910522263f44a14904521ee00e497c84ad0de21ffc959847d09fd3f2e7e59087210241fc2d1846500c600e49b792f8a89b11942648ceaa0231324265911a89fb05d4a268ff517d2044c80584fd201a401c2648ceb28aa4f2a27ecff5008e401c03384c90b460fcc40592b30a7213f427c86eb09524042677d085098e13b484790910dfa33baa26d44d17d2044ca29944b28ab16c4a085453959a07145fd829d1985509e2329426a8a30f941f18597097d513e14d80b2a89b2fa40ba8113284e11949c45427830233aca148bfb289a) (ReplayFast.packedGroup 6 0x48bc921885f23ed02c61058fc304725224041878b25723fc4a489141005a4a640aa85b9282a02c44908343069e09ec133820f001e07c2490d48904163f0c7f8802d282a05542dc892123a6014c0f883771232099c107820d06aa01d41978308924352242bc946081634a641058fc3005a50543cb81ef03e6093c02980b123a60edc2bc83cf0256049c4908772a82b15cc2cd8599282a474a17bc07505ed522610594891f855256027859905b207caa49c20b01063f0aa48c57b2581523e2cd805307d152361288a4aa917507490d5489881647daa43c5670aae1a62a42c02d00ae01faa41c05307cd5206040878b25724b02096c12d03c951fe21e83cca8fb20f4955c30d010505560aa92aaa8c3403491752418b1a1084432415584163f0c8fb8155211f10249174155a48247dc2d3820b1f860174a1e815523a61634847917704e23fd40ff921b0f9e1084186886500fe00b47f8508f82aa474c92091f70b4e082c7e1908f287a3d2c7a4807328fe4504a3e803128c2486aa3fc053271151f62c6842110ca3fc48a0826504a22ec2a3dc05117312196026886482ab49048fb85a704163f0c02e908f287a00cc98a807f08c61e2c3c4921b253218b49f893a522ee05548a0858728f30f3c9efc51d0799055603985b504163f0c02e8f4b1e924e24008804f100241e417393df21b204540aa819928ef041c07953df80e63d2c7a493890022041c9ef547584163f0c20d922ea74b16a49d2508fa11e40baa39c58f28d70b3c0f9508f84163f0ca1e924128d63fc4a39802b006200cc8a091d30b1e48bc847878901060fdc20d8865243551cea358ff104163f0c9208057287a51b43c4908fa60a47dc8478770a8e316a442c546585765192a37c58b0e061732a35c20b1f8649041398057287a00b404c946d0f121e6ca3580e6a8db082c03d8fc2a8d7490423491f6a8d30c3403d54678b0e0f32a32c58503c9518e2d3802d28c3118c98a545f82820b7aa2ec4350bcd422e15283089047208c194412da11604b2847c20b1f86423c1ff804d23a5516e3819246a8ab01fc99181fea87b50f4a2a820b1f8608ac8a0805323a6516620a922ea8ab515491e802b001e082c7e1821f046a08ac8bb91b3228216d499a804f1002436483c82e700b2045403e878927e205648fb84c9245d5056a0a9242a8af1c249235455841608e47e1544fa8360fc2a1ec20b1f8650f41159140a11f082c7e183f7080a0ffc847543d84163f0ca2791b3287a087c8bb544f841608d47e1543d84163f0c11c923d0b1e16d40f9833b0b9d506e988807ca69f0fe49d952c1806e094497f513d807a0ae40f2510980ca0ba4a09500b8b3207ca803c03f07fa0794960935c92330ddc93b43f58282499213bc15d0245082e105810904ed082ea0d8919228201147f883f503e60ddc10543f5a45e47dc1fa923d080e168c80389192282166c2cc91d3248644f401c939f0ff24c1483f91088417506c93b8267245e47dc1fa923d080e401c48c9141008a09dc1059177269e402a105c34f06aa01bc105820f065e0c242b1815b266d4d3e110826f17910fd6a0d900723ee24648a0804504ee48bc7a58f490b1e07cc1bb944b22ee16bc034934f07f610048e9921b257e0414085848d205e3fc493b85d104de02642d8924108d2039c641879f09d620241fa534f84ee402c13b934f123245042c7900723ee09dc084943ca89701140379388a87b11947f88099281a511c920541b923245040228277021e486c322923d2817163c0f8513da47a48bc92186eb23661c3c11b8c02a00f09dc9a791f7200e09dc04483f7123245040228f4b1e9211c421493890b1e45dc0f9913d236608749d9900aa27b401c8e9827707ee24648a0922f25be0b3c92190790b0600f480687f9260a5084805c103205d401e2128423200d246613b8103201609dc084902f00be073c0ed8ff104ca00dc128809902f641e408a8181236608a415c891922794eee01f8587201a0ae49bbc8030f0207929a7c10f2435423603485af2749403625683ce8fb708b420993fc84ef05d413b477b90460caa13bd1f721b209dc817877b1fe2010491784df201a1f6c67591768fb7132402f804104de16bc846923d269e203c3e8936f0fb54d3e26483f327ea0fec847d21b23a61634432508d8b5e101c11093bb07e540361fb90d9099240bc02f900d247a168c1f988072532423c90d842323a62014846508fa1b2132443f902ea01b4364264902f084e486c43fc46515d109de3bd8ff100824364917806b012a0fdc13b917700ca47dc26485af07e6201c40792990fa24dbc8d9817f20f204549bb8199269e09b40ff8215201a450491e92df084a490c84791d284ef47dc0358fcb24821dec7f88041012a0fdc04d90d9245e3d2c7a480670992169c1f98807253221fc91e8425271216d48e99141041e161c01f83cd04ee10f406a934106fa098a9fac4c908020fca955c87f24791dee917877b205e4aac9fa53fd8b0e4bfc94b83cea7eb01ac0548095008e01148e9914104ca09449fa8bb104521f6a9fac3fb23ed4aae95591f6a00f401c91e52aba45e43643bd902f0992137c52e92ab201a48f2955c0a9084a109c8e9921b08c2110456e500d80d608848bb8fcb10ff18ec920477ba01a4364917817b20f2045401a817b20f21f6c045809107ee)))) (q (q (ReplayFast.packedGroup 6 0x1e2c3c4830d257218b4982883d25fe07949cd81ff20fe0da4150838d047e0d043ee82f3062e51942e3924328b648f216ac0a1228215ec91e81550ae616149e69242859b16c438185ce858b14ac3a3427f84163f0c84791f6814305541058fc301420fdc8fb840b247a16c496b41a580664f549cf40a1814247da08bc02f22464c649c840a18f9a05540ab8fcb22ee082c7e180a1247a163c08b9079005e0b540d2827f05a20b3492182c503e20b5c16391d307764b1499b809b04cd0b5e1058fc3005e016ca1e93d4858b082c7e1802f00b650f402982c523a509fe16a820b1f86045c83c802f014248f42c7815502ae3f2c8bb805b287a07cc02991d304fe490c162d3d5058d09fea448154834b0b541058fc3022e41e401780a1247a163c0aa85b102ae3f2c8bb85af0f9a074c02d943d1e963d2400981f3058a0b4416681a5249643620d2c0270042047c32c85710bca0d7c13f81a501f50b561058fc3022e41e4017815502ae3f2c8bb85af0f9a46cc817936d04da0b54010945885ab05540ab8fcb22ee16bc1058fc300b6045c83c802f287a02043c4930507e61314316939b05ce40bc3e6819f02d90b1e2599386822f028491e858f02aa16c43e6820b1f86055c7e5917700b650f4027947303e640bc16382d5022e0b5c3c4883501010b5e08b815502ae3f2c8bb85af04163f0c02d943d1e963d243169305273607fc1f982e704da13140b681a506be179431540a184163f0ca1e82d7014241e40279495059e490c0f985770b36474c01992f10dd648ba050c2d702aa055c7e591770b5e1f341058fc300b650f47a58f49005e02043c587890c5a07fc1368ff1058a0b3492380f90e7e0d7c05080f50c8a041c90d4ff184163f0c0179299282a07cc029945723a50b5e0aa81571f9645dc2d787cd04163f0c02d943d1e963d248d9902f1fe241e4017808126da1e2c3c4830d04da4a643169305107a50549cd83f305ce13149c7924328ea008416b81a502d951d60ab9459833e03ea16bc01101420b5c0f94ff18f9a50f40ab820b1f86525408b92430dda15dc9788835806600b48e98ff101364b123e6c20b1f86055c8fb87cd247a102c0aa8fcb22ee16bc03890d9287a20d40415457a53200cca0ec57928f1492e04088358f124c1441a502f82aa055c7e5917721b2082c7e191b3249648ba3e6c15502ae3f2c8bb91f700e24364007943d0b1e07cc159902f23661fec17487cd258e0ca436e930ca05f003c2c781f302aa0cec9864fcb80e63f2a0abd45702fa055a5ccc5a50de24bd20abd1b31732082c7e1902f00ae02c48bb941d21b20ba40ab541d82de515a5cccb9928b2474a5ccd45700a250745cc922ea83b515c058917704163f0c10c8223044e45048d9947324792e665cc8ff1292648f4920921b28ea5072a49c20b1f86107ca0ed493016245dc1058fc3205e1e24316941d10b648f2a0ec789260a2e647f880b122ee40bc920921b28ea50848fb4b99a8ae01440589177205e082c7e1941d247a089c2d2949b1732490c2bb922f083e1baca4282570b8d526e058917704163f0ca0e923d0b4a40bc11383f7290a1e24316805728265274a4d91b2a79f15849e7549d816245dca2b82e902de4362a4dc17d28ad5076817820b1f8600b4058917700ae48bc8fb85af0812526c210921b28365072a4dc58d288e0552a4cc02f082a4032a41c04b03e151b615c81dea8af515c83c54618b36520aa2bd02f016245dc1058fc3043e00bc02b807b0f1218b45f485af23ed4e260279472816302c491e820b1f8640bc0aa85b900ae4e2486c949923a6515c8d9823528c245049f683f70842020c91791f724361e242648465260a0fbaa30c20b1f8608d42c680570062518415c946d057641e43c4924309720144982922f07ce0fdc21091f72436132423283eea8af16340aa945726195266058923d04163f0c817805702aa00cca4c9243293646cca4e9141045601ec3c59299245e10549cf549d8b72163c98683350676200400781f2a937082c7e18033046a51b43c59299257251948a093ed07ee4e7c9175499816248f4a2d8154a917162ca44c7072619516610594591f854e260aa85b900ea4e2440046518ca20ac2a30c20b1f8608d4018805700f61e2c95c946524861e2498281e503be151c2c3825123a63fc4920921b283a51bc923541d84163f0c02b83f7283a47da9c4c20b1f8602c491e9335236608d403a902f02aa16e402b8f4b1e920b9ca3094892282163c9c4802b261a01ec36e878f258e0ca2a44c20b1f86015c018807b0f161e243c792b9260a4b1c0f283290a8e15cc2c386dd23a6173421083f7291647daa30c0b1247a4cd48d9815502de41e415e924328b7162c9e6d45b261902c6058902e924301249e6433f8b36014c9ad40b1a912082c7e1823901061e24982878b253205542dc8f4b1e9202c4490802f067e4504025941503e607c4a4b94610b4647daa4bc20f24d22002a30d48900ea47dc86c8835a0fe48ba19fc20b1f8600bca44823901060c3441e878b257215ec97b81e523660acc0bb922f21b2518436e924707660cfc1738835099247daa30d48904163f0c11c935d23ed24861058fc3047241e40c98645248e486c2a1810d1426146c52f40b1a912082c7e1823901060c3441e878b2572015c7f88099292245040589079292a) (q (ReplayFast.packedGroup 6 0x143471d93350c92383472d948b1c8e137472b84cb0dc20cd4634512586ae1434324950a81bf241c00a801706920d6c13385110a0e0d441ab850d224a037c14194e729d208ac11c82350c6e394c7988ea70b1e16d432485712a17538c32c54e9920e539c31b94e8aa1312cc15f8c40a9d3358ca84822903023a9aa73c35b120e0d2413394e729d154266b180451ca553a631b94e8aa0f541c02980471a7d541e6a580451c7d53a62888d9f1ac60954023845f06823b2aa73c907005653a4a7385810c6e367c775805d2902102478f54e986b60d2413385110312062c962845f0316062496286371b3e3b2c12a8340a9cf18dc72940df920e0d241ad826729d218dc06f4c3380561444283850d00f601747224b818316061ca734953811a29c206fd4e50a22367c72980df1ac6011c22f8ecb088a2ecc116821512a5037e6cf802b0456292c0f187bf0f861e6406f4341888a2eca06fc30d01be041c1a08dce81bf367c288845d1e0e110c28885070a1a062c0c38c33170202cc06f94ed81f63742a74c90706920d6c13385110312062c962804508be18dc7658d9f1ac6111412a8bb3043e08e44a9ce7f1e6224262da820e920f0d241ad826712e6241c1a4835b04ce06241a8818b29da53944ae8909050e0a0c0ea80290776254ca7e81071115254ea7283bb1b36393c763844111163c0c08294e90456357a484d4e50312062c4a989091e8209c473d81d50052158c107490992a6062c0c380fb0312062ca8281d500520eec48454e5aa0e53946cd54ed920e0d241ad82670a2206241a8818b08be0eec01481d50506540ca8289532a0e53b46cd550784a209547275505aa0a09cc1378e7eaa0b1444283850d1b6a09c46e855038316061c07d55019cce09bc6de54ed9b0235cc6be826f04a6254a4b9c189031625ca483d4ed06920d6c13381890316241c129825512e635f297ec35b06a24bf2a78c18b030e03ec136945492e707c40e9855b0051241e1a4835b04ce25cca7694f10a22117c483928d12ba041ca7e54ff87120eaa4aec189031625744af8028a9fb53f4221843f1b1153f66c784451d7553ee081928c920f0d6c0c483510316061c1408953121200a44b0890729f62572484c18712c6257c48494fb81c636f42228d72a9e30d241ad826712e606240c583bb258a00a4a78891729f353d421294f7a9ee08541158d42a9ef38dc10f8d3ea9eb53d411682211c6d53d672582151ced53c61a4835b04ce062c0c483bb005215744b9851107ca11740c58189077653c401454f3820a4a32a78c56b0aca0d6c1a8862b050253be083928ca9db0d241ad826712e606240c58d9b1cf653b401481d31c9e094410a8916a9db0d241ad826712e639ec6cd818b030e0eec7638ee7007216bc03494ef1c9e09442c3821525fe53b43dd54ef8ab607c2a76c62d17d24f0e0ff93c31b99539e08280f092e714440c4818b03aa00a41dd855b08be25cc6cd94e703e2393aa73c3bb1d8e156c2dc825112be110478194e71e5a53a411585d1084e357aa74c2511235539e116891a92e714441dd845f29d2094c4af94ed29ce14441dd845f04a6257ca76855b069217c44b98da8a9db094c2ad83bb069211143208ec30be23b5c4b9c973059a1caaa74c55b077653a412a895f088a07c471f54eb8c823b0aa74c1f11af9539e3208d9692a706240c5895312a200a2a72c2531af920a61bd88288ef3131c3bc93bca9c70b440f74ad589e213cc56a54e1877e136aa6fc5930b2212eaa6ec5e30a25536e0eb81d5050153660a486890985535e24d84bc83eb0b640fa54d584920a1aa69c3bb077a1162a68c67b0d1a15c2a67c5610aaa1a623d8c7b10a7553362cb947b07ce532e0658196a993142428184dca98f0e0439354c582720b820fac59903e9530e1d282898d7214bc3a3428585120d3c14254b58d9a52d2a60c13b097952fe2958753297b0e943a44cf78cca199c67b54bb8b760832a5cc4a3024552de1ba929aa96b059c1844369872e1cca161c36903ba0c8c16154b38b2a07c23aec75d253552c61698694a6931a9415093490e6152be32984a6a95b16540f754ab8d761d1aa54c3812535529e3ac94a58d061c9aa51c52b0e9552861029354a93f184491b549d87164e1aa4dc38b0e6102d605f80b4a927090c1d28286a9130e5c9c854758c361cca05ac0b5005151ce15282dea8b7140c22e54598b260f9aa1ec50908b9215642a8730a84f050425f42f183ee0bc2a0ac7dd0f654f662dc820ca79b01cc1435395893e048a9c8c6190e654e1e3518730a6db04e416f53118936136a96bc07300514aae0638266a52b1ed423752598b6e509a925c4ed0a75491e1cb92590e61204e409846aa4871884399523d86aa098a917c49b0975486e1a78262a3ef1ab439851d387221a9439851b3a50a511a8bbc81b10d9450621d8512a1b30144a16508f8b1e07ba83cc05b081216bc040931107e540be2c392c09fe308a416b4fc3895a00f494a83ce9e97163c41ac04503e11f3611492c08bcb519415d8822871b162c166434180ae01ea16bc03f28ca4a5c9cf42d5823600a213fc5af03fd08fe34c8693054a4f62105c1190561067e173826d033e01c49ca816c82af00c498d949082ab4aac3e140a1a3ee0b540aa81571f9645dc2d7827f04163f0c05091410062016ca1e922f00fe) (ReplayFast.packedGroup 6 0x167e2bc8189030a08dc2cf85c7210620e441e929925720c340418d311a7200e481783cf273e34fc2548d67009e0b6616c814a8b3f08dc2ce859f0b424b643c5912101063d9296cd2991ec144860418d629ec316942d185a10b3e16742bc85bf25b23d846b18f659ad64b4c6b74f6180664f241e683cf087a12a47aecf651ea23d749698f609ecb16447ac8f5522423d927acc5910c9a1fdc7ac8e8b27b7177499253c39de63bdc3fb8eeea5b3484c4df8d4f1de63bdc9e486f71ddd484e1dd842e9c1313244dd4c618b260f6a629c5a10dca171a61fd41b105d241e0f482608fb706240c5856d24250f6e22883e4868301741178080859b088c04041df8312062c9ed4117898e41e206fc681097d001e483802b06920d6c1338511000e366c06f845f1d8e045c6af8045008653947278dfd03be023c0f38f03084e3cb478d84ad0fb5079e2208a7083bf3b9c0ef8dcd29e63c0c22083f918a1077e77381df03ce07be1fd8f1a83cf043c53741df9dce3c0c1fc846518a5045e003834906b6099c48380df1d8e366c01581df1c9e013c0f38f2d0472105c08b81ef0c763d020f7d50304fa0b3473d4117800e0d241ad8267120e037c763802b1b36077c727804f03ce3cb420b82391bfa373402b81171e35079e76381df1c9e07bc0f383ff1dcd07be2c7821f046a07bc73d8ea30b6a504440041e79d8e077c727858f1bfa079c3c587890f1e4a64961862d258e0b1c7a283411dce0f6c73d85b503de538c40082b31d46254e17383290dba173a1edc18b030e16bc42c93c28683163c00481ef1e360acc9f541df845640bc3e1830d1dce01741ff807e81bf366c029804729ca393c6af80df03bd079e78d808308123b9a0efc22b1e363b9c2048bb081bf011c6af80531c9e08ac0288dfd00560f6c1ec94690f161e2495c930525fe077ca48946d0b0a0acc7968ea31e8a3b9c3838f1b26661a643268f48800f241c1a4835b04ce144406f80071c1209540f3804708be0d040478953187e53f45384c3f884e53aa4a9c255088a29c21a0c0470a22117c1a08e088f7f060416d4341808e09541a094fd12a50d06087849283cf0d241ad8267120e037c0038e0904aa522c61f81e7088a541c6a5805118c210f428692d9068212fa0f3c00701be241c1a4835b04ce3824a458c3f1a9e355c12a802b2932541c6a580511a72079c3df879929ce53bc69a54e7813202caa4cc51107820fec22f8c50987f241c06f800706920d6c1338e0929161444a4c83c1088a117c61f54999a961084630c6411ab530fe1fb890701be001c1a4835b04ce3824a458d5704aa53bc69a904114e2061459d834906ae541c6a581db00a234e41ec8c5d025630fc0e382db0676317c2798c60a917190c6a941e78b02076c12a81e303ce1f34a7b822d057e351c2dc8d5b26fe359a704c5111a62011c022804308be53943208d971c12522ca7e8d771b1214346c984bd095a3172a45c5b1084e51bc6d44e099aee35f46c4834906ae14346d182e309825422003c0071c12362aa34c3f70105382600380df120e19046cb85b128d238242048d929c1300ac02e807f0f164a6495c948b1afa1604704548b8312062c962804f1b1235dc2bf94991b2551a66cb834906b6099c10f822b046a36046be8d851002163c0f794118662173a704d4e525fe35f2634c05d0316061c07d827d1b0230ce10f8bbf8b5e53c2003c0df120e00ac0038bbf00ba30cc3208dc92a0609b413e8e77043e16bc0ff94f10f920ffc95c8ec303c6014c7254c3380ba00ac3208c331d86014c725822b03c651a43e14c3387fe41025dfc6411dc50e369919484859b016c2d294f082ab1074771407b82aa5242003c2cd0456160496087c3061a037c483802b0316061c0039481290a017402d8dbf29ce39aa003c0070456160496087c3061a00ac1c6805d00f50e361a4825506b6099c77781db06920d5c2868edf082a3adc02882e31bde12fc15f84af1881001e115858125821f0c18687bf0f320954015838d0166001c03d4bbd977a3b6c20d8ede977b10142048efa871b08ac2c0802b06920d6c1338443071a01445de83f70842520402e8eda977b110c115858125821f0c186825506823bec04184091db50d0621e92d90b620d249b0946f0e0e1a2497483411d660ae4704438d888a16042d8838d28de3b5a1c6c22b07ee520402e8eb6868317c462242cd871a095403c80df06920d6c133834129ee292c5de858b059a397a5dec5b10a220d243958bbf0c8617c40898bb308be122ca08434184aa037c483834906b6099c28881890a1a062c962804f0b1e423c22f8bbd0682538c39584c11866087c7338de31d0611142598c5c98672ecc2f88bbe868309547318e8f043e0d025dec25506920d5c188823517790e3612a80df120e0d241ad82670a2206241ab818b18d20c4411a838d258a013c2c7908f08be2ef616f8bb3059a111476b438d8b62083c13688011f9608d4188825506920d5c6d98c331cbe02643c6838d29161f4c16e8bbd053e0c845d554e98316061ca73c27d01f5522e36e823504aa00ac1738c330f161e3c3cb92c70166111471f80511bbe0ca415e8e5f0e06395a634c0df0b6209541a4835b04ce06240c58fcb100231a4962858f211e173c9f6833107ee36e47479041888a4102634c5b110020d241ad82670a0e))) (q (ReplayFast.packedGroup 6 0x30dc6a18d3f29ee4b0431793a4986f359c6a5850d009e34e426085d10966122c54543279a96358c2c4835b06a2143419387cd1a860a0c1388f3d29c64e246b38d39098212cc61b8299179d3cf66b7871f18870d241ab908f12e6013c16f47cd86920d5c2da85cf211e25cc4008683009e176619882de864f358c2c483491a7e1f349e1832704523cf2193c5891a7e1f34193843d0c1617642c38251039e0edc81787bb27e235bc621876f0b4e353a9f8c5070a1a192417b8d6b1a7a13746ab84cb1771310e6a38d3f06920d5c38f8d6705ba192c15d8d6b0dfa310c3778d56a78734fc1288d6306b60d446a1828329ee09c45d447cd9a7e16742da8d4329ee353c1388069205e18bc0ff43278b0e0d2419387cd1e7b351c2e787090e0e1c9a193c58700721f0c95e83cd2786353a042c0070bba0c9c79e8589010a1824a3e93f0a93300c40168d7ca8fb16c428383510b9e2004a08c6270e9a52aa4adc95b053626529f8c5b10692141c1a88627293217343a687270df21d1a7f9c22b205d3cf600383271d0601ec6cb8d5b1d8600b479e8ff31c9640bc2c387c3061a4494a40948500b63724a748e76a24b0ffc7714ff39ab6504479e91251fe6015ca748dc89fe71654042843d1e7a3a0c761807f0f164a641e685831e6a07d46fc8ff31e2d07d602781f4a24b39dc02d807f1dc61e24a7785af0c5a21646e44f3d8bba087c11582351cee392c74f81d50b7216544b99125002e15c2193c00700f60d6c0c48349031609849629411064e51f46cb8ec3005a3c5c79e821f046a53ac73b8e9f1e7216e47e5880105ee37241738e2300ae132c03e878b0f124a649f8939f27ca3cd4a4a8df89e7b504401694fd0b6e4b4c79e54fd9e2e3ce4771931380ba4c4c99954eb843e08d473b86491d3d52c62d88626a8fb16c400385dd06920d6c130850706a251f4a588ed30a1a16c41a4835b04c2001c2ca81d30bba0d5c38186590ae2189c2d8800706920d6c13085950bba1d343aa86070ba2122c442829d113552c62d885950b9d51f62d8800706920d6c130859528fa173aa4cc35b06a2062c0c3848b0c5603cc140547d8b62001c2ee834906b609842ca818b03124b14288818506a2061c37e87010df20ed439386070ba24a8c24581cc864f01ec00385dd06920d6c13085952822062c0c492c503a6352c6ad85b11a9e355c19380290ae2013c69c85cf095a1b74a3e8d4300d2522c6ab8d4f0ef235aaa3ec6dd1aae353c4008fcb0d6a34d46b580630ef10c9e6a785b1031606249628595002e51f46a1880103e6173c7e5833105661b7469a8063064e522e37e8d6e864f351c1738d571a9e141c2868d6b09b2131c9de894110160a749638326a8fb005c6ab8d4f0b621654283850d0b9e07cca3e8d6b09b2131c4a0829d043a267c19c8d46a8fb355c6a5850d0e021be46a384bb1ace0874255893ea823062c0c492c52242353c6a593c387f6355a890d12107fe105476f51219d6e102475f407b800e0d6c0c48349031601ec89093c328224b141308e82a8235044a34c41f082e3afaa08cd4f07fa352a9e1c07b2786354c20c8d56a78701ec20e926b88163b6a890c07b1fa2107c31d8f1e9eb318ec775407b80f63b7c03d9121031606249628ebf1eb201ec93591211b2608e4016805d00fe1e2c94c818b03124b142df8579079a10f42178f290a861242890c07b2242364a96ccd891d07164c74151219eb201ec8908e46a4d701ec3228efaa24308e40ab863b00b6015c78f8e7329d2371a307c5670c1d3f4631d8d629ec30264234940c9eb301ec6ab4ed38e8e189a755c22d2921374e3228d528b3f0f5c014407b800e0d6c0c483490316167c03d8d311a96164c96282611a7e08b4a48863b2572358c41c85dd1ba61bac6b38d6f0e3e18226e9c18b03124b1469f822d0af64d746a7407b8472374c03d8d891d5618ec3228ecb1d763b5c7ac8789260a3adc2d1933310be3acc7698ecf098a3dda7acd48529de36f2755c23928f901ee11c800706b606241a4818b258a098403d947d031606249628d7d0af64d746c5407b80f6062c0c492c50b2618ec3228e5302263a0e228808480f708e403d4dd38472001c1ad81890692062c36e86f10dd61b947b092c504c244847ac8da31d56395c0ab863b00b6015c7a88e831ba60be47e851218472369c72d81570c76016c02b8f551d0e53a46ea4f598316062496283bb047244843fb8da91cbe055c31d805b1eb144860c58189258a08e48908da900f6397a890c71f0b260eec0c4818b0c1218342b5926a9ec314347478ecf1dae4484769459f800e0f042cf86dd0de21bac37292d904723d8296cc50d1a8e359c6b78d6b224316443fb864d0e3e52c425e4f659eca16e42db8e869ecb3d542dd8e7e9ec3001c2cf808300661b9437585790f164a641e784e91ec2168c0198579079e12a49e14f61806615e43c59299079e12a43c4930527863ace02e83f28b3f167c11c8eb30f160c3494c883d1ec24bd2759cf650b3d3abe7538eaf25a63aca7b2c2390105167e2cf8d311a8e00e47b2822d044234fc6a19121100a4e7c69c94951acd44863248d6b0b421fe4982863b1ac616e417b8d3d20fe353a7b2cf650b4216946b586491a853d9601c8579031206142e39083107234e494c92b9079e4e7c81784a91ace34fc169804f0295) (q (ReplayFast.packedGroup 6 0x49c6be92c516fe362403f878b25320f3431e85471b3e4c542328c691ae5049e02e80070b120d6c1a481db0062098403f878b0f124a6498294671b1218f46cf85dd171a182406f8d81284216bca788d7281570214055812704560d241ad81db04c206240c589171766246c5d8859f2605049e016808500f626b4003851106b60d24283850d0a9a0984722805d024e08d4a0d81f4824f0174016858928c601fc72987890bba2e3498286092606037c093454d810a01ec4d685110312062c962845b0a9a062c0c492c51932062c0c492c5043e3214735454d805a0174a0d8511010a062c0c492c508b602ac03d89ad000e153411a8511010a36b22a6c05d03160624962802d0a9a37bc72d8ed3265a0fc43ba8e669da7141c1a8846308ca3bbc2ee85b1277e1c243808ed29ddf14441ad850706a214340c58187050653b272dc18b031238069628c849bdf01749f04c8588564fb22a6c05d03160624962802d1d1e153410f8e6327c64a643cb83cd29ce151c6dc83f11f96118c753454d831606249628e8f03a6061403f8bb3164e24e43c580292532013c0f483cb1bce04ac5ed40ab805a0214003807b135a162428881890316093c1288c850f161e2494c9305015607d4962845b171a062c0c492c50c7a3b2c5af8ea7058e538c7a841f58a22141c2868e451c76017409393350c9238344178e5a824f0174a7b81f4815732143c493050f160944127802d010a001c03d89ad0b1208d4960812728c602ac72985dd171a182498180df03eb38dca1085af29e236ca06fc3bb0b6206241a483570a1a062c0ea932500520f5c06f85cc8157518c1dc9299049e00b42888189030a062c962845b171a3b2c1e6854d0b063d440fa80ab1c01049e94c8251049e14440c481850316390c962845b1d6e0edc1e6854d0b063bbc0fa8def01572c9c0558126a58308d404285110312062c02e8e43258a36b622d8c9988562fe2642c08500f626b4642805d00b601647358e1b266a3a4c11a8082990b00b403e4b5f9ca63a9c9c48e00935b14440c481850316365c6ad8eff1dc600b420283b900ba321464c82511c96074c962845b085a3b0c5af89ad135e02ac014804f1bf24f8c093d2990ee6049c1e54c999b2e356c77f8ee3190a0174202802d0a2206240c2818b1b5a392c0e992c508b610b47618b5f18a226bc014804f03d237e464c812b00fa4c641e54dad990a0174202802d0316061c115946300fe5204798878b0a8e1e5ca738dc929e203ec13e8e76990b0174202802d0312062c2208ec3258a392c11594810a8e11dc98a4149829212f2638c2610c19310e0b38182979f116c3054bc38c7a358a48fc58906ae14342ee93bf0ae21c1c38086588c5f01fc99193a4864f01446f940df8ce6196437e8726810b01ec06f808506b60d4477183270c5d1dfe11a8e9e8c5f01ec06f8d5b010a3cc46cb818b030e3c5c2048f6101f6372206fc085000e0d6c1a4858901be09843178d31123e353c6b185a7031606249628d4b00720d6c1a885d10b9e0fdc7b08d571a6a540c141880105ce1dfca458d6a8eff173c36e85d107ee131c8218d67258252546a3877f1a71247e6b1818b03124b141ad83510b6a16cc0ef8d430506013c1388d391ad6353c6a585070a1a355c26c84bd095a131c642462f988653bc1ad808506a20a1c0c581890692037c13092c516fe1444283850d123e16742da85b32a0a31243a5821f0c5e2f4c5e686191ba1247e62194ef06b602141a88287031606241a480df04c24b145bf81d3030a14341079505123e00a40f4804f097a312410f805b163a2f0c03f8bcf0f1204ac3168e0128e236b2624cd811cfe39ac7b08db4923f541448f897f043e39fc73584691b69310e0c5818906920d6c06f8261258a448261bc2832a052dfe01680331b11037e042835b06a2037c193d4ef050d037e042800701be0c9c6218c372a062dfc0e289092a0a44845424b7f9886540c042800701be0c9c61b8b7f224231c25bfc295030e0a446248b7f0c3a038c6e74c37800e037c28892a3091630dc9f84da39b460a541488a6c9b47368c53353f186b60d4414393f1121254129f8c185151e3cf628d8a169887001c2c483490c1618342af8f3d0e4e310c817c7090b9d368e14d8a8298873cf400380df064e368c62193c29b473cf46218da298e330c414d8c709b47001c79e818b0312162430585690ad600a401580df064e40bc1fb8da31c7e391c72b808326324f22817c0070b12182c2af85d09b474fc4041878b25725194767902f1b453cf60c5818728ee3cf29f8d3c31b0a3a4c7478e3b00ba161ca4053c3845608d471d52c18e0e173a79ec0070b12182c2af80df064e02141ad8351050e3cf410f8235041e173c3838e629e7b0d6c0428351050e001c306871f0b12182c2af8349041e173ca82870717520ed414d8bc68c5f015c42c87cf061a448403f40df8b121434228842121b20f84305860d0abe037c9b04327810a358c69880070b120d6c0c4835103160c9c304860d0ad215ac2af80290c5e3cf46a182830b52540c69a809900c24b04426821d29ee538c6a352c188d2353a79ec085000e162469883270c1a18242af835b06a23cf2317c35b06a218bc79ecf3d211f0a1c1074f3d8ba230de245928c8c5f352c6b385831ac60d6c1a88d43050609c4a818d3500c2) (ReplayFast.packedGroup 6 0x1434130896b022608b41938bb3008626045d883c30c162edc2c884c0811f191400380850a2201ec0ea897d08b6079c2dc88010c723f2c4bd8ec3088237244be8ec30312062c77183f908ca27246738ad9011e00a231cc5b90bba141c1a8863892f702140f385b9000e1774288807b03aa25f422d850706a220043228d970c7316249df94110c0d07d631d8d9e83cf26b40f38f070c763bfa0f3c07b010a0d6c1a8818b030e079c02281df12f5079e03d8085135a18e428881d512fa116c003835b069209844e3851108b6079c62d8bb503ea11046be822d1b2d07d6761822d1c7d079e0fa89d30882079c0478c5107f2103c77149d39d6e118c76549c78312062c014855b0ad2182a31cc24f12e618e44b54973808a25ca31cc9c71b2e18e46cf49c784a218f472949ad80f602141ad83510316061c2da897b841e0a1c08180f292d7363c128811292c325ec6c44085810a4a34042810300f503ee28885070a1a362c1288e44810b0d241ad896104c2021403d800706a20a044b580fb2a0a167ca7a895104a225e475587c3257a26b497c9500935b011c19349799b9209bc73b49519c6e09bc6d9459f8bba4f1207dc96b06a20d6c140859f0692258413080fb12a2094472144739c6e53d4a1d8e4a81f702141a8835b0502167c4b0807b0a2206240c5897d08b603ec01485110a0e14344bc847292fb06240c583bb008e00a24bcce6b042a39124b5c59f1b1525763a6872688e71444023845b149a023c5e68bc908e62f2a2cfc961010a0d6c1a8859f050225746c08d731afa0854232826f179925761a8835b0b3e0a04288896b06922584130808500f625f44bc845b135a11044ae89c704a2314404781e6938f38dc9db8db30b5e119404c826f281d25760c4818b005225744e989c692f30d441ad828112fa06240c5804703be00a42b589790c5654124e9c25108ca36ca4bcc97929f224724bec18903160fe44d6804703be00a42b5862b2a0a25444be8251279526b671f8dbd1cce0944232826f186926060478a1314ae02bc525497f86b60d4461b497b84a238fa4b5c56906920d6c4b08261000e156c28883bb179d2586042807b000e14441ad818906a2062c0e992c5008a116c0ef802901f6167c140896112d61aaca82496b92f625fc22084651b7925866c08d7312371194137897e8b3f53ec03d454d86764efa07dc07b1b163adc22088a3020639ac1ad8351050236fc137897a810b021476d40df83a6011401440859cde01ec0c4850d0316021406f80fb0442085410e8eff02263a5c0e992c5008a4e2496f80291d7637cc78584c10966260413781031b8503ee6c7807b01f6001a193c1890316245c48d802881f716bc034818b030e03ec6e1809917d221343e4846925723c1c2ee862b0b62077c77f80452922044a06fc35b06a202ae0818280810b4a347378d8f00f60d6c0c4834906a2062c1408dc304de223c4468029008a0984089825114cd01ee1ad83510316061c04280ab1db6037c783807b050639bc07d82710222370c2348a8880f702140558d530b3e363c03d89ad06b60d244b082610226094476d854d03aa0624283850d0316246c0148327266a19242718e1f1e1e13345dc432782263b6c02e8e97177a0c9a4b1c2bb17550c9e128807f29021e2c2c392b91d7651b41934961810a01ec4d680ab1aa63b6c2cf854d01be3c1c2d3805d0312062c9628ebb07fe01fc3c4930512c24ab470f907f1df5258678793131df5153602e8189031608ac11a81131d2e4b1499a86491d76387c78783ff187d037e04280ab1aa601ec4d681890316037c10f822b1cde380408940df8a9a001c2ee807b010a26b42d8862b0156354c76d805d0b3e0d6c1a880df05022efc73740df800e01ec04289ad06b60d2406f8e5b04c1037e2ee8589171a182406f93028a9b02140558bbd1aa5076e75b805d08c611947658dbd0bba16c4315827d1866399a055c0ab03b6167c23b854c83eb07d46c5459f8312062ca4c92c516fd15360ed854d1b16101404280ab087a001c03d89ad0b120d242cf859d0b4e16bc2d58d9f1b02369c2ee8c6903aa4b4c3038111114e4b822cfc05d289d153603d8085135a02ac220854d087a001c2c4863d1d963b5c2ee85b10c4e181c3a693be8a9b076c0168085015610f403d89ad000e0d6c0c4834903164b141308b8d0c7a12047298eeb0456017498a85472901076e055843d00f602144d6800706b606241a4818b1a6211046a592c504c22e345e140ab800e01ec04289ad0a2206240c580ab03b634fc962845b178616c40e985890a9a1774313860706ae143423e8d6f0e3e4b4c3a7865913a615c22a6cd4f031606249628d4b07f210ac67341db815634c46a7807b010a26b4003835b0692141c28681db04a209842a6822929ee351c0ea85b5266a192469e84e31ad613344b5891f18c6118c6b1454d86920d6c0ed8261015634c4128800700f602144d681890316153469c859f171a4c0c1dd8051122e00a22cfcd4f0312062c6b1846318b625844b19127260515365e1834906b6076c1308d3104a2001c03d8085135a16242888189031617742d88b8d0c124c0c1dd85d125de0f5c6ab802912ca12bc093cd6f0e3e359a055c085177a021403d89ad0312062c0558d8b024e087c1158d811c0235f20fac4631b3d049e02e81890316))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c5be8ea3046a2f0e2158bfa96fb00cc9c482d11bfa3d149f082c69623357c796823916212d160258511030a062c06c913108b12c46773846508e210c45fd442d8476020a058c0ad1b36012c0e98189031600a47738b111b9a11944d9818b0312074c0568d9b009600a428884711dce373423292c508b24cfc49d81091abe08d4751864901622d1499a842c968b3b9c283850d09c6389c26689de962302b46cd818b009611c42888189258a11640a8c0ff267d02b60548b451b9a30d46288bc31abe087c5e18d5f168a373423880a9000e00b402d807f0f124c14316878b03a21444054845d030a061c0388ee71c4e0ee42d7939b07e6054c0a88b7d162202b43b94c519cf601cc03d4c35978630ec6af4bc3968a3734054806b000d037e0c4818b01bd2d165a284651dcd2d165e18e7b01ba11c428880a908ba0d6c1a4818506a2099c140826f168a31ec0578c3497872f0c6af80a900de001a5e1c0dd08e21444054845d06b60d240c2807904ce04445e18ee698970b3c25f4c3b88363c6a5e1c46517850556202815498733c1c9d28e6e986f3bac619ce2b1cfe1efc78f4c31843e3a2a5e7d26107552f165d9846708ca3baa5e1ca2314e602bc56c4bbfa4a228aa5d9c5110a0e14346e18dd108c636fa533c21f047239da3e9c2351cc51dd62029462853f01ec00787751a6a01cc14f834906b61f4c1338a671abe34c412a8d4f1a8601c469e85070a1a061c5bc940b1a7e078c3dd862d2736054c26d8bb894cf502ca7b47d3853e01ec3ba8d3500e6350c038835b06a216245338d63050609c43e98d6f170b16cc37e85ce94cf0a7c03d87751a6a01cc6a18a67043a21346a34a67853e01ec3ba8d35109a299a5c0d2d325c1299e2ee85b100e234f40398d4306a20d5c6a3830505d218ac0758a50923f1c042e7484d803a007c2d8891e853f356c6e9807b0eea34d4698829f04da299a14fcd35053e356a3e9cd3d1a86353c283835106ae14346b5830f09c613341778c6c853f01cc6a1822100aa353c2d781ff0f961f4c3208d5f001e06140c3884d053e19141d48d531ade299c07585430399299e0c389d3820e03da3bac7751a9d271e182821d05d22f124bdc45104cd1dd63ba8d5690ff2de40718bb4909b093c4e3477581ba01ec283850d109a350c03a8d3d09b613243ba8d53022221fa3bac07b109a350c03a8d3d0992141c28684db1a620d6c1a481870eea09b41398d630f2a099c6af8255170a038c63147958b721aaa3bac07b109a350c03a8d3d0a0e143426d897b0eea1324698835b0692099c6af825514ee2ee40e2829d18951dd61ad80dd06a20a1c03d80751a62015400787950eea271e12894b31a7d1dd67418d4b07f634f426485070a1a136c62b8775171a10ba3cac35b01ba0d4414385dd00f6082403a8d3d099234c402a801d001e007c1a483570a1a093c1308595264a07cc3ba860729a2196496987268eeb10f42288d4b00720feca7387950f324c143fe877507e525ee03d80751a7a1324283850d09b625ec6b18469190125ee2dc897b1ab61aac3208d5e92f716e4283850d00f601d426d8d3d0992320469e84c90a0e143426d8d31138e25ec63b484d81ba01ec0fb8077109a08740bb8d46909b037403d81f706a20d6c140826f0b5e34c404c805517d221343e7846508d21f9c6a98d63138e4ef46b580f90e6e35ba4e3cd3106b60d24283850d080e0fec1f58d5b1a9616c407c93610d56099c6af8255187226b635c84d892f710846a586ab2082357a4b5c6391b261efe26490788c7300bc0be8d7683cf1c04a0340858b5e441a03dc00700f6021419381e687b718e41ed83fd08263b7a31cceb71d86101c75f43db92d63b8a193c593008e108c1ed41e7864e079c042807b06b60d2431c81d303aa0984a7a891712c21efc12894f303aa36041a894db1ae609bc48e47bf830a23140e98d7d015e24dc440848b12f624ba31cc9ad06920d6c03d8639008a09841938085138e010c08787bf291a35da3dfc50d008612f402287bf12c209446c98413095a02445fe47bf869206141ab8bb7163604ac3df8baa938f010c02280790a1a541c6ef810f1c8e12f42568a5a935b01ec31c8045064e08dc11681811c7518e6193807b0312062c0148639046e141c286817b02ea060425e8de709b638547478e931d3612b44c0c4c913d125ee1fe8e428c73021403d810f11090c9e03d832712fa18e2193c1e71b2e0d6c1a481d3002a07541308e4b29ea0944193463983ce3b0c31c807b010a0d6c0c483490a1a062c087817b1e2e12f46fc84ad11560a640148a75008a09824b5c3fb1e2d18e603d8085021e079c6cb807b06b606241a4818b110a00a40228261291a392a0f3c08500f6001c1ad83490a0e0d442c484270ba216c42da85b303be0a0c3a5804517020984a8281e717a62f345d486191b3e094472941e786b60d441418299187630d430c8e53042a39fa047cbc9053230c2042c07b000e144404281d512fa116c0f385b9011e25ac77f8639100125ae03d808503aa25f40478ebb03ce16e400381890a0e14340c5880112d6165402281f300523b6c1fe897b046e3a5c32482f725be0b3c1988f0f1c3e138c7858df30982133436f84b31a3525ee4428093126525ae0478d8f010a079c03d81d512fa3aec00385dd0a22116c1ad8349030a) (ReplayFast.packedGroup 6 0x63c76380071c9e161c01f80df07ee05bc6fe900d2632448a003c38d001e012c003438d8f7e525406f83f7071a3cb40448f031e363b9c2138d5f00ba1efc6fe818f1d8e12b448d858f03e60b44751891f280e3d2248fc6e90ef1246e36e86f90ef202823dfc0891e06037c1c68f2d084e357c773818f1d8e3c6c2c783f706920d5c7a293c90ff24c149998f490b661efc0f9891f05bd1efe06f80891e063c6c77384271abe0fdc0c78ec71e8a4f243fc930526663d2440187930ffe4acc255805d00664e2475186ef059a13ec73d84c90f7d0e360e9818f1d8e037c0c485070a1a062c1c68d5f1e363b9c48d8f45097612ac5be808b02e200a471394e113012df606f838d1abe3c6c48d818f1d8e3b9c2d1857903a60fdc0c4834906ae062c6fe803d201a1fe4982907f1c4e01b4014855b03e605e416f491b81be0e346af8ee70b463c6c0c78ec70af20fdc96f8ea30de252546fe90831f86089426384c91cf63d243dfd2ad1c4d0e36773823901be063c02e8ec700660fdc03f94570f150b661368b7c83df0174019807f0f164a64a3c418f81123c0c0c78d9b021a246a0c7c0891e06037c2118d5f08423cb411c80891e06037c2118d5f1e360b646fe81ef1c9e062c0c492c5005a3b9c02e84211e5a168c1fb8185030e02043c4862d260a41fc1f88e2700e201d46e68e7b03fe038c1c6818f14210b660f78e4f00a6022478180df0846357c0168ee700ba3c6c2108f2d07ee06240c287bf01020c3441e885f1e8a12e416c47bf8b36014c0448f0301be108c6af84211e5a08ec0f982cf1d4507be0448f0301be108c6af802d03de37f402880891e06037c2118d5f005a108479682330af63b9c78d87bf1e8a1bac97847bf83de37f40448f0301be108c6af84211e5a08cc2bd8f1b1dce06240c284b902960b4c75186f125e107be0448f0301be108c6af84211e5a08cc2bd8ee700ba168c78d83f722464bc43c486eb0de21b949828f451d463d24759907f098a0adc9b88e7a81bf037c3df81ef1b9a01ac61a412d8b0a0afc09641ef8f7e037c0f78e2700da30d20f7c0891e0607bc6af810f18b63b9c0a68e7b0a0e0d441ab850d03023c6c26d8ea3060a13241748aae83df037462d8e7b03de3b1c06f800f01123c0c1ad834906a20a0410f826f149a0434133913129ca2ea262dc7bf01be01bc61acee71abe102478d47bf83de3b1c06f800f01123c0c1ad83490f7e30d40868267176244c4a724c358f7e29525bec62d03fd0e360448f03021a366c1c688588f7f07bc76380df00aa022478187bf1abe01ac037806d021e373473d8ee71c4e246c78d817b03a216bc6cd91151bf91efe11c8f2d03de3b1c06f800f01123c0c920835b0692099c115940b1c9d07be06f8055001e07bc3df806f1abe30d411c822b046a3cb47278ea30b1e2df40f94c3581be1efc0378d5f00663b9c0f78055001e0d6c1a48185031601fc3c59299257230d42a385a3079a3cb421e93ed1c9e098c97f80d929c930d606f87bf1dce07bc0378d5f0066015403f8789260a01d4713907f1e351efe0f780df186a357c0198e7b1abe3b9c78d821f00aa16bc3df8e2700e237349ba8858986b39ec0f780df06b6141c1a8850d00d601b46e682811dce389c78d84db04de132463b41ef83de3b9a06fc00701123c0c08680df1dcd246e0268453267d037e48d8f2d01123c0c62d84531d8e0ff40448f0318b6114c763843d12363cb41ad8349030a141c286818b186a357c02080d11e3605d41318e2709b6382406f4c358af208e40198c350799316e1ad8349030a062c06980d70096098a61ac03300ba4f5248dc00701123c0c61a891b1abe3b9c28383510a1a490476383ff021a4a346e684691e8216c48d985d50ba2125c3a9858b0b1e1d1c7a28e4f1e3612ec38084ab1d4608bc5fe4c5187fe0fc261dc04901a130d60448f031236357c773807b24823b1c1ff810d1599246e003810b015b010404a408988e2246c0568d9b01120d6c1a48263021202c248dc91b1b9a357c02b80891c9e00c41158c3b00fe30d43c587891d464ae498294651e8a3b9c23293150ee20fbc2d58f41098a3d247bb8f4c986b3b9c0448e4f006208ac48d8dcd00ae01fc3c4930508ca50c498a877107de39ec2d58f41098a3d247a682f9223d2d162c3803f16234c6c97f491b811202b46cd847106b60d2413180ff016314440c2818b01ae03440268458811302b46cd84710a2206240c5804b016239ec5888089258a3b1c22c933f1dce01a42d7891b01fa357c019821f29e1246e0568d9b0316012c0c4808903a600a477380b11cf60d6c1a88dcd0502246a044c089168a389a044cee7162202c473d835b06a2053461a8dcd08ca0a04044931e986b01ac6af80b11cf63b9c2d78055162202b46cd8187043e020c3c4862d03fe09b45fdc0ff01ed2d167738b11016239ec038806d1b9a357c10f93b281130d6c1a880dd08ca09bc03b8281011231d2588cee708023c6a058c189031602c45888d5f00de4b1476383f91dcd2c4661d80b1815a366c025847101620154039806f00ea37346af8ee71c4e11945a28b110b1e07cc5fd8c511d4608d461a8a59005e031c6fe8141291d31467138ee70a0e14349c482d11bfa3d1425f8f1b09b613242578d12986b01f43c493051e3613241f74bfb88e237346af8ee708ca)) (q (ReplayFast.packedGroup 6 0x4c14316835106b60a043b880890816001ca1d8c490bba18ac7b293131ce504462bc83cc80ef01ec02a80891b2e3724016877f00fe1e2431680771c4601d473b85af10b101de6e48d9700f6039403c814d022201da0a7c5dd0e6e18a2088c007001e1dfc7b08f310b7201542ca801d003e044412781f08223001c2ee8099005a02241a4807f0f161e243cb9305016620bc21e8f3901f72e0430340e580f60154044800706b60d440c3932729321e7403f878b0f124ae498280fb077204441368281040a0a1c03a80e51c96365c6e48e23039e520412880990ee6151c5bc814f07e503961dc807b00aa0224a4c807f0f121e6c98293270b460fcc0ab8db31afa383404c80e5029e054c492876c82af01ec02a857b0112001c0ab864503de4b646c740fb9dc603ec4168e42909b4eac79a479da64e1dfc771841d082e3b6c75b8e831eb104469938089030e04443bf80fb1b7e21fc5d4477f8816102478b4111811252643bf85110a0e01e4088932700f60154286807f0f124c14426879d14ce2584722479d949a2f24247879c94cf01ec02a949900fe1e2c95c861d052220b479849619b661dc4729484d976a0a445e647d388d24c523bfc0790222001c9938e8301121dfc5268ba901f6258414d83ff178e2f240e5879d89162f4428b8bca8eff4c9c3bf8295052207145d7478d8d9a138a088c089030e044452c8a31149a038c6e486451b851dfe1488a4a8c7339dc31d8e7e85ef01fca42863883cf114495f40df9cde09bc6e14089800e079c06f878d0b2a25cc03d800f03e2093c3bf81f305a20b3c533807300ea015400f835b0a0e0d4428682391dc637e46cb8e231b9200bc3ce82f70c920a1c79884e31e7209cc044479d81323b8c2ca834906ae143423484651e623bfc2ee85b9264a196496987270c0e10f422880b322421e5c9f1478d847208ac72540df83ce037c14f8d5b12e608b469f42f78bba079c1ab850d14ce16e43bf82f7047208ac7718dc91c46392c1dc805d0b2a25cc03d8d97003e003c0168099264a07cc0f882cf05a2093c6fc8659022a506413680e70f3a1e7c3cb877310121e34a73855118a201f421e8ec307ee4afa3bfc2390efd079e2c48c5b03a625cc03d801f109a16cc0f385dd278e4efa0f3cc5b12e6037c14f81e70fa608d475347d381be316c4b9829f03ce01ec3e98c6b18c601cc618846916f931ae11a8e9298c70fdc9f64c31846a36e25bec5a701be316c4b9829f03ce2df4016807b00aa513a5bec2351b09079e426858903cd213642680df18b625cc14f807b00ea05dc3e9484d909a0d442da85070b621d2c5be8c5b0b1225cc03d800f03e6037c14f87d305a24e24286940b097e30c42ea83b30ed21d8c939948f0a8610aa618cc5b01be25cc14f884d0b6a30c25becc5b12e6037c14f85b50fa61c24618484d98b625cc03d800f0b1207cc06f829f18c62df442685cf066230c4634c35b06a201cc143820c98c7162462d897300f6003c0f9801f01be0a7c0e9835b06a20d5c286830927ba1f4c039820d050e17742b886770cb11f4e10f87d292e7012c4b94c5b81be53dc2da8c5b1a7e08a46a38b7d1add316e06f94f704564f0c2da8e5f16fb1624817464986b60d44a0c93cd0c9127962c983bb1c8e107c0ea85110312141c286818b00a200a472280750b463834264907f10164acc4f2945907d2114421849e5895212e427d86eb1cad260669386191a291df63be940292e7165412f81f081bf05d40bd897312fa0604283850d1302318c21284db13ca01bc63480df18b62df206fc06f00f608a406f8e0c98d301bc28885070a1a01ec11480df1c892df60378b7d00f608a406f8e4696fb062c0c4806f03aa00a426488ae93cb141c28684db16fa087428684bd0312062c6f18e731cd627947334c63830225f44c085070a1a30d4675809500d6136c5be821d1ce639ac264835b06a20a041498a8c96fb0874708498196fa2604675806f18b7042403d49819cc6260461ac109010e01ea5bece9b1bce38540c485070a1a062c21284bd1d1e136c74989e5895a13244f489e5011600a24c0ce1500ca074474d8de70a0e143404a806b1b72136c74984c90b5e2604193854b1d2e3614200911493033a6c6f3850d097a3a3c25683fb19e525ce4b9897d801e010403d497392fa060474f8973043a39da4bec18112e608dc1108e6292e70754037897d00f604243df891b885202523dfc455267d0e3613a846918d62e1a0c7c4b318fd037e12f89728113133464040438b6e18aa003c0891e06037c1fb818f1d8e001c727803f0b0e0e346af84271e363cb477385a3008608c475181791c4e41fc4039299201a05fc6fe404381be0224781838d1abe3b9c2138f2d0b463c6c0c78ec7000e393c2c383f700861fe494c9305107241fc9ae8e270de205e4751404381be0224781838d1abe3b9c2138f2d1e36063c76380071c9e161c01f83f7031206141e7900d095237f4021814b02fe0acc75186f1200d0e3678d8ee700ba063c76380071c9e00fc06f83f70a0e14341c68e2709b61efc11580808f7f037c03c818f085e3b9c76380071c9e161c01f83f706921e2c3c49299260a4f241e7933320fe3d142548f490b4e162c32686f919d23d04349873725350e3606f8079031e10bc1c680071c9e08641178e7b266a3a8a1c6cee700ba) (q (ReplayFast.packedGroup 6 0x7c2c485dd0b6215c42e686270a0e0d441ab850d0d621d1ca3786588c730f3494b92fe885b108463042f7887a10b2072c00f00ee0d6c1a886390b6a0bdc072908e81834c6c060477f81fe4ce23b6c78b0f124ae498283f10a8e169c97f8e5281cb003c072807a85ef01dc31c85b5001e01ec00b80070b12177417b93248c731db4007807b002a005c00380770b12022431c800f00f601347338e6b07fe00ac73f897f0b4e1f4c6da476d801e01ec02680770112001c0fb805b22421db44bf95050efe1e2431693a503fe16bc775477f805602023b6c00f00f6005400b85890c7317742d8857105ef18e417b46498b5e50ba31cc5dd002a005c25cc3490c4e055e5c0815688e7016c0fb807f0f1218b498293a51872508477542f78c0e033430440c18b0e44f203bc00700ee03041fb854b28d2030403b800707ee152c8928ec283eb04343df415583a6012c01440c1818201dc0aa8ec300660224003818503163b8c02e81f51c96097c02580d901a210f422a807f1dfe1e2c94c83cd01fe151c6e482d988ca4c520fac05d02aa3b0c0fa80491bf2161c02e8033011201fc3c59299201a3c5a0fac1551d86161c0198089030a062c03f8b450f16093c94c947f01b105560448007031206140c583bb009a115c2a580d9267e093c12f8e4b0062055473b81d500523b8c02a807300ea01fc6e48e230f161e2495c930525fe1dc441785851e623ce47b2884c82ab00c403c805b00fe1e2c3c492b90c5a4bfc2a388591b92040421840e581fe061c99c40c180ee001c0aa80c1005600cc018802f01ca191403c8089000e06140c581f505b2036412f8e3f1bbe164c1f484b91c8e279472b8473262e217a060c64501820224003818503160bdc02e807f0f164a6495c864901b218e4127882d283a0b62324c43d022207d231cc08900ba01fc3c4862d0f164ae494c80070bba01e40c2850d03160364127825f105a50742398e3f03aa16e41dd859307d2181c4f28757097d0bde0448007030a062c76d84550f7e040406c8dbf049e097c02b8e4300fe1ef441641ef80ae0bdc07f8dbe8183001c2ee8089001e19240f7843d018218e494c81110c8a07d2324c04b009a003c044824f017e18e494c92b9105a507471f4639a73a0bde0c5818700ba016c02b8e6b1b7e09f407841ef80960124026808903de1e2c04141ef8112001c95c81ef1bd638fc2bd81e50c160afc2c88ece83df4a64a0e415580ee07bc7ac8089000e06140c5805d00fe1e2c94c92b90c760bdca0e8ecb02aa115c416842d849e036217bc04d283a3b2a16cc1f5030a062c07d80d301b2040412f811283eb115422b8eba83df001c0158033006218ec0aa40e58a220614283850d031639140728eb682ab06140c58ecb01ca394a07dc185031636f46d980e588ae02ce12f80d880ef01ec03b8073016618e4044807b00ee01cc059800701ca03ec0aa802d03e9055603d8055011201fc3c4862d0eee09c403d808900e601c461b40fb80f601546cb8e771e6200b431740b3800e02cc072c79d0efe03ec77140b380ee001c2ee807b00e201cc02a808901ca02cc6c58e6b1c3600b403f87890c5a1ddc9c5826d00863bca059c08900f6015403b807300e2001c2ee80b301ca168c0aa8d7b1b021e844b58d8482ab02240c3802d00fe1e24316930502aa38443bb826d13a505562d180070bba20bc83f81550eee09b40218f2482ab184c0038f651d0e4b4c74540e59dc6365c73b8e23005a16bc419807f1e721e2416c80428167001c2ee807b00ee01c40398089016603940aa8ee31cee388c41980431e71055605980890f8e022403b80b301ca001c2ee807b00e201cc02181551cd6386c9c58ef282ab01ec03b807100e602243228e6f1c3e20cc78740e580f601cc02a826d01ca3b8c73587c70eed039603d805501ca365c73b802d0b5e5152072c07b00aa19146c78e6f005a4dd43bb40b382aa49ac77f407781ca01dc0598ee282af141c1a883570a1a196438f8746816736fc0448d8b000e03eca4287890c5a50ec735878b0f2e00b404c859500f60074007801f06ae14347ac85dd0b724c9431381f303e2093c059843d0c0e0bdc77b40fb883a3b6c1fb841703ce3ada03bc0e500f6015404480770816168c0ab807503de00b403f93150f161e2418692990f2e4c1441e842d01f618ec6e740fb80ea36bc309864501f510b603d8075000e165400e800f003e0d5c286809908ca11a407d8e2b0bba16e4992862703e607c412780b3087a181c71982f7a9a21cdc32c40fb8b4601541f984c503ee001c2ca801d003e0d24417907f1eca0bdc2168f1f1d7e3c942ee845101f510b60fb8f650b4602240038ebb1e0e3c3c2ee88411e164e3c74b82f9223e3c4a17bc1f71eca168c0038595001e007c04483570a1a15e41e683cf26ba10f425486dd05ee3abc0f982d1085a19649ed8f54885b007400f83490c92400c2ee92e10c0d0bde7b28089000e4e3c7ae41ef8b46102c0448d731af607bc3c4930520fe364a0f7c2f7085a36120abc5a3081601ec02a8089000e0d6c1a8828102ae00b46b98d8110b64b9c3e78d9f0fce17741f980431b26131c6d3415786a20d6c140807b0816015404480070a22141c286807f0f1218b40ab8db5274a37440f78dd50b6e053c6ec41efa626371a0abc40b00f60154044807f0f12) (ReplayFast.packedGroup 6 0x552044c5a10dbe171a03fc2bf03c9015e340872680ab1144303402b80ae01fc6a7807f00ae00ac6a980551a6a355c14f80890312141c286818b08ca10049d98d4303aa037c6a583bb009a00a403a8d3d09b6132460a40df9aae354c20083c1178500ae02b807f1a9e015c03f80df1ab6001c6ab829f080e168c0fa804d0055037e003805506b60d4406f82870bba015c03f829f08aa355c044858912e649045c686071a7e352c6a7824f007e0fec9fe84ab024d037e06f81011212015c03f8d5b1fa204043ca80068203015c03f80551a6a355c04480071a8609bc0308d4f04fe1f3c3f381011ab6101c97393bd1ac644ac6b5410180ae01fc0038d5700aa34d46a180611a9e0a7c04492411a960fec973859f1ac5037e03f8057053e001c00781f480ab015c03f829f000e037c007805502021efa02ac05700fe037c6a78d5700e234f40398d430b5e015404480071aa610047fa93f51066358c4078d6b0fa216dc13f826d029e35ba06fc05700fe0a7c0c3933900ae01fc07f829e8133026476f8edb081a3ada04cc0991d7e100475d409987f60fe477d407f986a25f404481890316037c03f81d5110a00a203fc0df00f6061c99c80df00f625f4003815703160d6c0c48351050201fc4a8888d111e00a203fc07f07ee001c4be80df00f6026499f845702a1037e045807f811201fc03d835100de0d6c0358281149a077c003897914aa0f6c19380df0806106476f41df80fe01ec04480070f2e01ec035835100de0d6c1409505149901fe4be80070a0e143404c81570a9607bc0ef806f00d601b426d84fd02a20f6c2d8807e82a3062c0c280d1049e4cfc21e808901ca05420f7c00712fa152c0f7809481cb161c07241ef92fa4cfc003818b030a03442fe809900de01ac97e807e83b705d426e40b38b0e00fc0594157830a062c12f80d082a33adc75d8e67276636f207dc0690c91039601f86388057352c0158057021a0a7a059c2c7057e4dda015c579000e115404481850f7e035c01580490096093c69c8d3f00ee4ff43e192b909664af441c8d670b8e164436e8d6f0e3e02ca06cc5af00d218b499881fe816700fc2c39467079e10f425493a080ff022403f85110a0e143473f8ecb1e0e3bac9a78dd080ff54141ad8351050601fa04cc10b0f7d01de01f858725fd015e00380e500ae01dc890842d177901fe0c380f715122f145d984691db5015e28380990a221434003807701ca03ec2168eb700ae362c059808900f6015403f878b25723fcc722878f258e1e243168589041a3bac9d28e6b0b6a07cc63485cf05660b9c19886dd06523a4a02bc089000e06140c584550f7e040406c8dbf04be015c0ed8e4281f7026476d80fb0132001c03b815702a225cc72185b503aa03942c480890bba07bc75b83bb08ae15c425c860683df076c02a81ee82a3055c0038973013239ac02d815701ca001c03b80891c8600c403f87890c5a4e9477585dd0b62076c75b845702a24bf20edc03100fe1e2c94c818503162d1417b946682af026476d809901ca01dc003820d01f718f4775409981ca01dc044800700ba026401680b301f6363c6c980830f124c149de8da70b6618f46cf92d31b5103ee003807701ca026405980310066000c2c4808903b6044c71f83bb08ae4cfc07f80fb27661194a068e371ca607542da85dd0c4e181c0ab857083b725cc00340b3806200cc0c2818b085a2dfc71f84550165026602e80e500ee02240038185031602640ed82d9085a11543df810101b2093c12f807f0f124c144b08b451b7a1dc476542d983b6026402e80e50112001c16c897308e601fc3c4930512c21db45d98bc50ee23c1a3b6c05d011201fc3c59299000e06140c593150eda169c12780d9087a115ca338eca88e7061c039877e85b30d6c1a8818705062fec3ce931517662f142398e6e83b7026400380770b1202242ee85b103b6181c304843d08aa115c127825f018e0b64003845708aa16c42ee805d011218ac136879104fa2d1475d8dbd08ca29623c8c00708ae022402e807f168a1e24733862d04fd0b6602e80790f2238fc03f878b0f124a6431683cd0a8e4c54232862b1b6609b413e827f1c6d076e03b85b1000e177404c805d01ca162403c808906b606141a8818b097215b403f878b253218ac3d08281264a1e6c06c87cd087a11540ed9467079a36cc3c8854705b1076e1dd8089000e16242ee85b10ada3aec0ed893a8f37001c07280990f36093c12f810d077601dc03c87bd1b661e44232842b13651ef602e808900fe1e2c95c800725fe2d142a38ebb03b64c523d0c00701ca03fc3cdc1850316034c30280d08adb007c99744b98b6217742b6856f0971055e2ee834902ad0266003807701ca0264106c07b003a16242d8801f0bba15c41ab850d277e083432c86770ce607cc9938608841b00742c485b1003e17749e3409980ba022403f878f258e1e24982862d0f1601ec1dc80e5000e01dc2c4851106b6141c1a8850d0f420a1c3cd85b500ea1ef42a385510b4e367c6e88e2b290202644b0877303e6045410682b312a62d7a3dec05d00fe1e24982931507e61ef471584c91e3d1ef62348daf0992371a3d0c05d00fe1e24982862d00f601cc038879d07e61e849d28e11099239ca3d0c07b00e601c4619479d8b4e16bc73f479b9892541413f4797803a)))) (q (q (ReplayFast.packedGroup 6 0x1b043884c838c3618646414f418082034a79cc5550c513cd615583089e630e2c796c32107553c963f68863270d08f6352823c9e3f3c4c10642f18d021c3211ec391062e0a843bb9247269221a406e823d0fba0bc414045bd8daa16f278dc64d0da53c4e2ff867f0e4535be1d08d6e9e1f4a6c39385f90bfe41f2785c6810e4535ee3a68d7a9e071a7c1784ef3840a0a02777c2ab06bd3b9e121927704c6012c3cd4edb892e044a769c385075525e61c789789d9f155434a4ecb8b661b6a763c233235d3b0e029930885e7054c179941503353afe2c586949d6f0e6c1da46858d0a15c2757c26704c63aae025900a9d4f08b41158f969be7140c22d47398e7249bc5f44671877e0eec25d40498096012416d466d9be61fb22a4c6710a9219b2751c38b27212dfe3118b7e9d3f16e43134c5186f631443954e9b85be013c16e4e9383263822747c019001e0352745c39703353a1e1bd868f0e553a0e1cb819c82930f7c0a44e7f9c86011416d4e7b87ee1e8273bc5610b9d2fee2b185b717f600a2739c2251f1939be232901a9cd7369c733c58f0b160b82731c5670abe1b5a72fc3d30979396e2c886089caf16ec36b4ad195a21cca729c1d703aa0a0a727c52f0e95392e1bc8b81028e3822723c287050601cc99c4e4385b638040f84e3f80d64ce271dd28503e138de2ca86089c671ab439a4e2b89360f4c25d4e279c3e01d41404bbd8e322ef2711c04900960b8270fc287050216e44004e1b86f62576341895c9c2b1a0c3a694c69a874a6c2fc8d428cbb19743b7414386f2050a708d177099d383625185129bfb1a246fe4e099c02520c16d4e0185b6166416f4dfd828e4992628c2dd0b2a31426fcc86d0e6937ce43187769bdf16ec3694deb854a21326f3c50b0979378e299926e9b5316c46d44ddf8d4e16826ecc06b00de0a026eac16329410b261aa82c904c5350e38a847301b614cc2db8d429ba7486c1da4dcf8ac615a43134dcd8ea20ed26cac5b31b2a1b4a0a8c4df00de05426e4c2350472087c8a64dc789421acc33b8c5a9b7f1c0c3b04d1586ee34526dec39726ce0da26dccfc1045a3dfa6dac2a5060936ce6a482371ab936be34982dc9b5b4c342e78da98b661d2a6d3c5cf261a16cc3a24d9f8b661b4a6cdc4a70a25365e1cb87bd02a64d9a6cac5590b9d364e2da82829b1f4f64a5d87449b1701bca124d89850e0a042dc8d8580de20026c0c17b05b535f61fb85c6986b0e9461a4d7b8d7611ca6bbc4ab230535ce1d192669acf04946b34d6f8d9a1d2a6b5c14d0335359e05481909ac71a240a082e09abf189496d4c358c4a188c61a4d478a12136a6a1d26f25c134fe2dd82829a7b1a3c4924ad195a221ba69cc16509bd34d6284845e9a63076461c476d87161db268ac13912a5217638d824706bd1db642e88610eda2b42689c06b0129339e0bd82e0997f07ac34382e09933126c9b14c8583120a9c93340ef8b961a1c38740ed81de03b2640c1e9027a0b820a1c14329952fb66408bed184d32061928319197d1df61e994d68dbf192c36f877c98ff01d41074c7b8d260b7a5f6c31b17d931de1708797098531ae1bc935098d31554a044c6386aa0d1c1ad8bca81db03b40144c61886211442174c5b855219623bec77d058d314616e82df009e07c2624c5230a4e2d9a3d4c6b90f5130e61538028986f14cc0af81a6986b0ddc9339279055215c2619c3d312d612ea618c97305c52df63658b7c982b0a0c5e2828697f7092414545118a2202c422e4be9874a1c5c36586c5179749e4a00835e978f1e5c2174bc580e620025e1c56d0ae2009407a4bbd85520d7a5dac5590aaa1b5a5d9c04d07d1194e3298570975f0f4c22c4b9988e6010c06d4b8d8a660e9c3a54b81828e065a5bfc6250ae12df6362857096bf127425d4b45848e5172568c7870755299e1be80cf04cd2796311945c93a70df4067817d032d25fe1be80cf24ed25f612385e692f3054c0cd496b8a1211624b0c377028e254e067819692a30504261493b84864952492c3d30985197e32f85528d6b1ad435f85709243090c13141f587fa07d20a7c427029d049e2d78126859b016c166434188120d0243fc4092625216e2c3900690b3104c9f445d98d1217621f0c59707c116161ca9474811315dc044407f8b0a01fa426c3a1296920ce24d94c0905f0de49b647d3844a2e623e6c41f20091f1e03393f48f7f00f4806406180c22fa23dec39123ed0f6e1bd83da8f4300fca33427f80d209fa3cec41527910b1e01e82c68f37163c0f942cb80ce20ba08cc2cb023105562cb81548f2f014c898475d86ea1d723cac42515a11e4638a818507021cac2ff85f90a2612842b8478b873a4b94a0f8746828b05140cb45d9854a051c2ec4777872e1cc23b8c52b07421d1a1f0d4cd07c11db692f886303360bb439846498d1212fa31ccd951b26144a2d0d2e3033512e61a1826288e714cc1d3874688ab1404216c689284d0f6e3418724867f0a0c143809b25ad0bde1bb923d05b90b662638ffa853f181494d420d8d6e4f020ffc44b0a2507d601985790b460204978878b0f124a6498283cf09d23aca0f7c1a1074a03da0efc0310af64bc20cac049032a4e9c4904119823219420abc05b0eed0556028939282a316ec400414f8b6a1742093d07f275e4422080c06f0b760cfa06fc1890316) (q (ReplayFast.packedGroup 6 0x288a161c86d102e1edc43587850a3614545128c3b09364db43ab8a2b14420dd49a986971a7e1c5443a88790a6e288c24b861908de0f4c72f80dd097619e40d9813f02662844161936925d6053450b84df09b60e6c2838bcb0b6616ec5fd808b085d30ee28d936d0a2a28943ab8a2b1a7e289c27686a3144630ec93f46978a361454512936d14421a5c515868124e628543ab8857853628723abc75b20f11a5e28d8a230a2a28949b68a21279a287434b885707a61d5c9ee93e18b6210a29eec51b0a2a289451083d326da1a5c3a88a2f0c3234fc90384ed144e535c0bd842a8eaf28941e9837526a621d443c87570bf21c7c5af857090af146c51193cd143a4db434b8751145e14545128a2106ea4d4c69f8a1f09ea170490186190dba4bec903481b874a1d1234bc51b144234fc9b6829f0a2a28944148a19142a284c34b81dd0225134e37984d31036215a9ecc29f27ab0a6c50a41618936058426d53cd8a364f2e14e8a1298774adc29d475788b211849268509086e1d5c260927318754f262e484289a7f146c23e8a228fab0d54510936d278e0d1428a8a2526a60d3443a88790faa195469f8570a78f17e4a2e47d58a2a28949b68a21069a1d1496d8b8d0e9a14bc5088a2b144e1f5492553538bfe1a2c39547d59056218c3ea8a2f252b0e5c9c347d59056497c4bc8a1b055a0d341a2887510f21f541c48a1d0ea21c9c94d868b0bf22dfc5be87448fab20ac92f897914360a9450c88310f0e1f5450e8f5d86c23cb23eac34d068a0ccc6e6465181c64a52161c515144a126c5108a2308fa14ec27a8a1f1cbe04cc9b68d3d07a612ec328865b024a0d549a987d51432284c1618f5d14294d4e4319353291228bc3a892eca6a714dca0b4d6b90da1edc1cb8d6a9a7b050469e41f580ba07d20efc23303bd0d060188340986f0dfc61b52438dee4d4a4f2c24b13c9312628c8c488bb30e5492144a586f2176203fc03b00fd0abe15784a49ca70d6c01585e90692099a15bc03b056d0cfe729833ea0871b84821500f829a403a87ac22d042a459216ac6890ce2536487a82d509854f167d0840f1f6d4f0e16e93c1a8f60b6a9dfc5190a3623fa9bec16726f94ede36d870ea7674eac4dd84e5136d358e19d8d62a75713ac27889e884ef04c413b53518b1a4d429d3c51b0a2e2c9a9d0c59707d14e7600c800f01a14e4e25f84bd0d2201341f24bb388ae2eca126c24d0bcd4cf69988fa1267a3eda9c5c37b0e554dde010801301a94d3e0e9934e851b221c146888ca6eb146428b8c10a6db146428d8a2c96c7146428d8b62a6d70d541528c14826b004c15381351c852e061bc8b80a6cf127c0b64a218a36145c51052e785524b9a9b0c4172385097e12f94c49b6736cc11a82391d414d4602683e685930ddc0f48c8105920b6a998d33123920ffc8f3534f83ae098a9a4d3311f424cf61fe8faaa663102c20b91bc999f145c28a8ccea5f34be4518532f8a3214544fa4e239c464d32993c5e9005509de2518276a647238427a88f8a63f145c28a8adaa637094c089531782ce36d2867d0cf046a08dc7db50cf9f2a08e48cf4cdb8b16163c16e4ba58b1a0f9a42ac5190a2a336a17ac85505e92e8e35390ce8fd71fac3f94b658a36145c28a8b6497432e8c27684f317412e8e5d184e517490b261bb82c89f2f145c28a89cc9a5734ac27684f31a3d34ae69584e51a4d3e261bd94d10e5537266e48f89044208dc7c04f899b923e2410e8f969b370a9c6cd460f8ab2183a6cdc3590552366a98ad3151f0e08547bc53158456087c87553138dda4bc2984c2a507420c1297ec5190a362cca41ac595106909de153827696d3146428d851716d14be6519829714754b9e33e933ca5c7146428b8ae2a5b30b8416f837703e14b5e25086c309b92dbe28c851b0a2a2dba969d1db2406102c7d84bb38b262eca960c17f02f24fda946c045012949ae0228d12a4a31c5c1529448a263165c3494cdda26228ea66cc355068e0b8a66bccd919ba13cc66b521b854e486a91ec59505c1486e098812280e701c40398db4a3ef25e45524c398a32145c66a4ad5a4f230e41af4acf95aa2bdc27a8acea2ef14dc7eb84ed09e62bca6d7c1d303b236ba89ec07100d6060a6d7c56f0aba36ba898ca33051e28d2895c22104fd449e52e84ed14c1336627684e519b1449616f864d18f7380463d468586c60d9c53e414b8036003c0a546758cea1a126a1c3a71a8504760c3811d034d1a5e3cb94ad0d2e1182691c163040a0c2a657c13b032d32a62cc869485ff0bfc6918cae85ff199465440c18066030208ec35f05fe0472008c011001e03ca329d26f0ca6144a88fc31f0646337a61bc6010cfe1c925e2c3a710022f1461b4d43830e1c5c93c8d42a22b0ccc1da411d823a195415842f3871e0bca847c68928bd254e1be8952a0fb4dac101414586fa03240a24e33872238ca654c663195141e61ba805685830d841604f39a516177479c429f86fe0a7a806c37f0ce61c9a803d2611da540161bf835e9ff7165c34c4ff38b2a181a7e8c597047d3dde93986050e6e1b245a2875681eb008400d80f49a47199c6914f658d9a4e6232bc65709460ac219ec33d07693d761bf86051d5e49ca7acceaf0e492b461c58ad0894b129432c4f558aca15ac3134f51893a12fa7a6c3611e613d2634092729e8b) (ReplayFast.packedGroup 6 0x162437e82f70e4a07ec0c981950b1a163c2b987010df216cc37e86dd0e720cac1fd803f232247fca32854909561f0c2f883d0865747048c191d70576094c0f087bb0c5a0cac194829505ce09fc6c291588ef719bc2a791088e4b1c9437e91ec8e4b1b7437e85b30df21c042c7858d032607ec8e787250f7618b43e092c7246e469c89a82bb007e179419582e7052a361413f916e8e4b1bf437c87010b1e16242c68193239e1c9489791a1245a00fca324725a26a0f6e129807683f7163437e81fb239e1bf40fd8fbf0dfa06540fd83ff23d907ee0c981950b1a16242c785730e021be437e86dd03f60f6c3928fc71efe3e6c2a4c03f09560aec2a494648e4b1bf42c6819507b63e9a0fdc1fb1f8a10548ea41fb83f60f6e2048415238107ee2f985f11efe3f1c7d384ab00ee00fc4f241938dfa1dec0fd858d0b1e1bf40c982292219064e0c983db0be617c40fd81950df21bf41fd85731092214c8ff43db832a16342c486fd05ef47541fd91f883f731640ca4193853a07ec0ca81930b1a16242c787010df21bf43928299158e313c17b8265192e031c66a848107b6042c5fd4725853a07ec0ca81930b1a16242c78299046a08a45638c4f04ca031c66a84810226042c7b98f7887b70f6c392917f07fe3e52392cf1f1ef90f6e8c3917d082a3e420fdc5890df21bf43914195832616242c785cb0df21bf40fd87d519962fc4a5483db1e1630dc3928f13169e324c6628c47198204ac0ee80af0bea41340ca8fd88fab07ec2c685890b961be437e829d180a3c2c61b8f1317fa2ec45fc85f50fa907ee2e586fd0b661be4380858f0b1216340c98d7703f6264414e81b914a9264614e86178a4e2c920fdc5590ae6324c0fd86bb0aae15cc30b8ccd19864a1430c91450576492230bcccd132626448c191b9236a440c33085f10bd61e843fc876f0c2e189c8db41fb93262fc464989910d3e32c418a82a1234e460c8dc91b52206339c33085f10bd633143d087f909761dbc24d81fb0db6331c8aa8bc505e62e426bbcd771ac633143ea85f305ee311a6bbc29b053a0bdc5d84d3fa1a20ba48b74ce79aee46e262cc7010dfa163434bd1a70d2e460a424c58d0b1e1ce489a469787f646420c9cce70dfa1be438085cb0b1e16240c9884918b2071434b81c9160e121469f4ce78dfa1be438085cb0b1e16240c9884918b2071434b8ce71db607245834edb89e213ac57c8b011ac61b0455083151569339e37e86f90e02172c2c785890326212462c81c50d2e072458384851db608bc7df8ce7246e0aec5504f85842e3e127becf8f07f63e4269fc4972339316634b8d3f053231627b9cf7307f63dd278fc415081245f411791049ba7142425d4d6b8a524c426a1c5010a891f563ea924498774e74056485790ae3df47cc82171f15215e42b822f044643ba42bd0ff0432453a424c6fd0e02163c2c481931092215a1e8d2bd07a129be15f817b20b9212637e87010df2172c2c785890b1a21240e28d3f0be6072453785f314f213ac2788a75245e29da429c03f09560aec42983d0959712145654bfb8226488415d919c944301bc1074857a36a08a48a1484983261bf43bdc58f0e02469c11491348327072437e86f90e02172c2c785890b1a064c42483a90ae61b743bd88570be62fec61d84f11762288452a4c3b8dba0ea442b85f317f630ec69fc3711ba530ee5d88bb709d648bc5dc4bfb9776297c510c0c704c91dee21e91cf246e28848e7866b234e44d41d4803f0ef60792510d135246e469c01f946513cb4a5c1e84849839221242f883a90dba215e92291b52286475415d803f0ef65192424c69726ea30323ead231095647520c9c6f90b121bf40c981c90d2e4dd46144549909215220c9c6f90b121bf434b858d039230a43ea8c1f098612ec284845f03264bf23eac6970a2a30a23c5d3ad0a891ce688e83fb22191a5e1ba872489a70a94197945e82d71a0c9c541618a3628849b68515144a05ac50e816114561a0434b41618dba146c0b5816126da288429b8a1d0ed24f62161c74d1e1611cc2fc8f1e82c3146c9b68a210f16146c0b58a1d26da1454512868114561a3c50c832106c21a2c33c82c3074e14cc0c38d3f0e2a21d443c81611da60eac50d8387142e2dfc06d874b0faa1c8439c41618a360b0c2998d3f0a2a28943f988172496058451342c38a3605ac50e8d3f0a2a289443a887926da288450883891446134c1618a2b10ae19e4347868b14320d8419083ab0fda1fcc92f881725d6492c50b8a27074a2dfc72748578a364db4510878ba4e628540b5885685871a043a6927300ae3c4c50a834506864b74161874489a7146c511816b143a4db4269837f27a9134e28d816b143a1454512936d14424d4c2698697a4e64f52269c51b02d6287450883891a7e1454512887510f24db451086790d1e1a0450c8a2b06c20c841d587ed0fe6497c40b92eb2496285c5138b7f0a5e1b24a5e85710e3e27920b5c51b0a2a289443a887926da28841ba875726a628ac0b58a2f0ea20e74a5b829f10521c9c6a185f9142a286432d867914221e2c2978a2709da0b0c3a2869f16fa286c0a9831709a50b0e43a887916fe0a4450b416ba6da146c28a8a250eae28ac61d849b05861a7c3528a1b0d2e28440b593648d2f146c61d8a2305861a7ca448d6b09bd0b0e28d82c324fe))) (q (ReplayFast.packedGroup 6 0x403e6a6858f010e1c6438a94951a76379c6ac86930dba1be46b684c71f85332e38d87150c0d021e04383f7199651846584e2d8a1e372e22d897308b1332e6e58ccb009e05043cd4dd79bae354476e841b1dc1372e66583f71b9617526ebcdd71aaa10046ac4dd7880a102477e4dcb810e372c7618cb09b97142c3244ccb9996021c6ddcd5d1dca10246634ccb810e312e625840b2209312e6a884071ab1271e6658d5107fa3532043c045010e1e6c76189c7188e3b92085c10b04cd271e0438ec3008a1e6c4e38c471d89271e1fe9144810f0d4c8a1806b00da01bc00f871b06ba1c641ac81d3010e271c6e08e6d1c3a312c772858f0ae20a042d9826f061e3bd41778a809897450c0368e1d00de39b4043835306b2312c188822505d20c1452849c7a286021c1a9806d00de0d644e3840718960c441828e75044a38846d8c2e914a1312e1fb850b188e325ca3092df1895271e8a1835300d61414036806f06ba142c1409159138e16cc2d88c6d89c606041c6c35306b20c3c28281a7071a384c7168e171b6209bc234821d17990e361c68db71b76372c6eb438d871a39947448e81099a0bb41398c6c871b0e347548f571b970874266900e938f0d4c1ae82811b9639e413781811c4a39e41a98359138e3a828acd143003e1c6c38c81d3169e15c42c78ec5228b0fec78c5143808a0fdc04a810f07ee011404a850f0a16443c3cb8ec3257e5184063842d08ba17542f48993225e3b742038f00a25f10642008ee493273b8478c84031325443e887912f1dc20fe477e512f881a0fec76e510f9d723af42008ec083db0d741a581ed03e61654133510d85d62fba432c86504cd44262068f18a20b107c77050ef8c823c1283cc7170c4d41363228d5ca03718ec75450098e321c5c2dd83030db53f7638c87171fb316ec36845ed8bda0f227ccc3fd058d18be38c87150c5d015638d87150c8a19046aa80551ac13e3e76886eb1d8132a63208ee88e73191475e462f85a232a2038ce7900b63ccc9d287cf061a1ce46cc804b0fce16a40e983bb1e323b94996846920fe372c71280710c5d1b6631e8f3280e301c4016802f1b321b646fd462f9cf2016c3178f329f171bfc79f4f7d8e321c5c36886d3098a0b9c7374f738d463d9a78fc7170ec207243b14edb8a863bf2755c9bf0d4a2632737d4350e4937e637e8d709aef15d49784ce7805a00bc6bc40fb84e203ec63cc61918f1335638b8dce999b11141e64ccb8816105c75c4cc79e32102c6ac4cc59db20ffc6b84cc385d60bbc70b4cc18d5a3ac474482e91c6132c66588d591dc20ffc7604cb1996235342048eb899630fec20a8d50992f3a742038e948dcf3ad43738f6699271b943788eb098b318ec7844c4f989e100c2078eb8989f3b741fe8ebc988f311c1fe84071d81311e77084131d7130d60ba8e2497f73a540348e64978b39c40348edc97231b9c3728e9c969f1c6c38c81d30776166c2b84b258c763d0a537c5b70c4d279631d8eec93273c741938efc81f709c407d49919dca3b141ff8d5c90a715e42bb8ed0909f5184244948e909301bc94645f58bea17cc57148478af20ff49ae46af898e16ac35748098b4a171a1cac39525d618843db8df88fc31c5c61a41958baa0654a2247df86f6529a3eac31b1da51f2e019857f079d1f06129822b16211e7e1688eaa8f1f085c09344fba22e13242a784fb033f19bc423882081cf039c0cf8fae8f030aec3bdc2e906521f7c3bd862d109d1dee3f087df108e18b43bd469786ae0d44182406180c2539c3cc87ca87df0fdc0c994448107020c8f291c1081a47b2195c2bb05ef12bc5ee419fa38210548f640e781ce3efc1ff91ce81cf0fec2048fa68107020c8e783f92419020e20082f680fb10d422e4003832616cc00183f70ba1000e37e87010656000c7cd8193084a5112001c6fd0e02067c856805900063f74016807d0dfa1c048d3819f215a4644264805906561be48dc81930dba1e243c7930525661c9483f83ef09f645542d38697236e10848ce8fcb1cdd000e37e8701234e067c8569191099201641959241233a1e0480d846507de2024405880f0f3e0b943c9807d000600140738159010609b417394bb22a91e0637e8701065649048ce91a7033e42b48c884c9010645547e5863d236d020e392880f0f26087c0414697895212bc1f3805120b9067e38086fd23221bf438092ad22aa1c0437e86970f1218b49828725098a16bc38086fd043e01849cd827f033e406a39cc02d20111a5e10f805d224605bc82e43d1899213ea195c6fd0e02460c8d386f923720f447cd879d10061e4c019832b0a92455403e8059255a42b22a4c05b20110f4619587010df21bf48dc91830b06469c67385b307a246742a48fdd08820f243fc93050d2e464401c863d236e1c948aa92ad00de083c7e590ad04da406c0338465221d1c962d7932a8d2f464426481752159152637e870106561be48c191a70a9246d48dc8973220600fc9cf88030f021ffc3d185830d2e079410a9155255a05ec85693f920b91a5e8dc897314de440a2a4c6fd0e020f44321919c87a3064c2d984270ba10cae38086fd0d2d0bde8e383fb23c9064e37e86f90e0215cc2c785890b1a06540c9872506561f8495c82f70e720f441fd803f232251948ff43d1a306475c15d825303c10cae39281950b1a) (q (ReplayFast.packedGroup 6 0x4a643df8e0502fe13de11b8eac8017002c27b8107010e168c37582211cd212ac88b44f7801613dc0ba84fb9c26089470b44f782f20884709400b820e1bac2d1850b0976021c27b800b20fe202c3f284fb095612bc76a8ded0c961abc17382ed1b0a3a442aa804e89f7021c88b400b820e142c25d885309ee1bac04384fb02f238c470c84ab098e002c3bc44fb820e142c25d84f70dd6018438782370a0a142c26c8eb11d22131c68d44f78b46041c0439129255a13dc83f84fa89ef142c2828107255a136c89486eb010e1c5440592b30b5a187c25584f68c3f08dc74845ada55a44a427dc2371c2d13de26484f70a323472083c0870b5a041c27d8ec11d3a08dc74e85770b464e3c41c92991f32187c6fb817b1ab1187e01993df0c6109fe982862d0e361c6438b8933180e15c42dd85b71cd23b34996862104fd041e0838f271e46166463686f71e55185676285830c5e39e403485af03a20ee438a87170a16049425982c709821fe431693050c2a1c9499685b7098a3ccc36a82e70406188430f8d270cba34a2317c7190e2e16ec17c86d28c2b1c6438b86d10da6131417c87251cf116b60838061010e1c6428287170a163c647608f270b4616b479186150c5e37dc02785550da24d0c369462f8e32142c38b8505268a39d403482c70ff218b4982932d0e4a131488d86d51e420b9c30e82028c2b1bfc79545ad8df618ba2b6cc0517fa19ac5ec41fd9d421a7c282835306b2142c71284e3061213341768bea820f3b040fe810706631c5438b83b30a861d9a083c4fb020e0cc479044fb80c23c621e5c30704464c02198c579010e1c6c38b8e9d05aa3a7c73a42d580d216b20fec10700c23cfc7ad8ed903fa19047a742cb82f235c20fec579010e1c6c38a871712e616543038e371b5610f41278039079a1fe43fe862d0f32539c6ed8fcb01f23a34136912a809f013ca3541959d4a08ec6b0410780c218ec78c40618e361c640e9858f032a017403081fd0916332c16585c90ae215b401280170f360b5419881071e461c0c79541078e2e1c6c3138f2103a61c6408385708663074c38c871b0b1e15c4012856d002e1e6c16a87170c4e017419883cb09f6041e2d383b9010e1c5408386190c2a0fc44f189dd10e2201c334865e89f71c547668f43095627342f889f487970f2c37e86f91ec50f2e7af87031ecd0cc628287170a161a7c26384d915ae281430c89de859701842c78c6d03fa173c2458ccb0b6633c46ba819483fb01840ca858f010e1c6c38c850506a61c5c1ac850b03a607f434f84d909f631b425d83cb1d823c8c1658df727123a743718235185e308c4a486ad0ae22fbc2da8306859716ac02e871709660b1c3fc930505960fcc710833118421a8c60e43cb80c207f40ca84fb0a0a142c34f84d9010e131c999880710164a6495987cb07961b843ce93e71d224e246f643cb832a07f428280610a161a7c26c84fb0b1e31b426387cb2666201c94c80871da23ab41e59389095a38123e5c6e9046a308a1e5c0330f960f2c678843d1995346e2558d1a89f7163c38d871903a617242b885050a161a7c26c88af098e133471088850663087c11a8e75266a3a720fec061032a163c043871b0e32074c6db85c90ae215b400b879b03fa3b5438084fb1d2107f615986dd006607f437c870106624ab444284fb043e3992198c33109f708d444243319d5a3a7470b8583095613ea0fec2b30dba01746e8880105ce0cc47588235065207f40404dd19d12087c4424db7832a163c0438c6d1b6e00cca038f271ebe1e749e988031d121e4c2a44db78e32141438b850b1daa16cc9a28e69043e3df26bac5cf0b6218dc56b4d378cba1fe2678c50b0976141426c8f471d923c748a180a098db1c6438a94951bce1a4a56bc0871d9a3c847a18f57006615fc999880725324e7c3df8f53292a380a451c8bd0be2228a083c7150e2e276c50789f90be23b2478e84ad095637fca4a8f4680c30184083858f288e021c1ae835327da0a0c54287170c362b5a5e4cc070c362f22083c0610b1e511c0ca808727da3a0410f8a5480c3041c0304bc38c3a186c6784061821a163ca23835306ba0a1c04380611b4235d4139846918e901862c7944706a60d741438195010e143c1a585050a160184133940b001e24245e18dd11d9a41047a14061805a163ca23835306ba0a1c043871b0a1e141438a850b1996174471b93ed087a16741278bc31d02374410f806097873d846db821f071b09c45e44195871a043c1c680450f36109c935809500da06521c6c58f071a332c4b9871b0e2e35346998c6d0912122ca588d590072163c043871b06ba1c641a981d31aca169c7b08d371bf2173c5e18c1505ce35c437e87031ada35a426390429bf31c5438b85c90ec235c2636c58f010e0d741a994470baa4fb46b28d45050609c45e4821d22090e361c68df91ac10e362c7871b06ba1c6428283530a1601142138f4b288e042c935809500da2124145856d0b6631b20cac5050b1e511c043835d06a6142c2ea819527da0a2c19d84e30719042e1ae834b021537e62c785050a1635342bf900f1ad237e42e785b30976356426c8d6d228712ac37084c71a3537e68a18df91ad9450e6b48d4d0b1e021c38d87190a0a142c0e9869f0976356426c84ab098e33cc4f485c90ae144166a487091ae1) (ReplayFast.packedGroup 6 0x1b7437c870705663bf47888e99095a160a095c1250e361c6438a850b09823c3427b84b30bda17c460f4127820e0184092800b1c5a1c5428581270b321304095863f1e1a12cc1e3412b9e023cdc21f84b31815049e083857f00c200f40058e2d0772021c38d87190e2a1c5c0e981271e0210fc6088939126a304c1e685eb0ae21fe431a859d0c5a3ccc3b793250b6e39e479d86a92735049e3208107801638b438d8715020e3fcc782410780c204940058e2d010e1c6c38c81d31bce049c2cc865f025612b45fe893f020d04ae38d87150c0e3c72093c061024a379c0058087024e16fc2148bfd095a12cc791412780c204946f3800b1c5a021c093861509662ff421482d5059d049e092834b015211040cb8c0b164e12cc0958f4707923cdc5ed854d065101862858061292a12ec09346218c8a3cba30acf4712e636922f6cc111272302c2b886630b92303a27bcbfd09563bf21e8c6411e01049e0938061001638b416a8f05292a3c3438a8efd09560f1e60f85f118150f1601c8ccc85ab1c6c38a8ff2824f0184a4a800b1c5a1c6c38a82d5087e049c2c78607059f163c043871b0e32074c7a382cf0ae216d42d88e7d1fea3d0a167c93f09563c72093c441087e52540438127059e2ff41e283c702f60f446c38da51b3234cc376805d2702211a1e8d49512e63a947978f4726263582167c00b0851049ea4a800b010e1c5402782cf0b2a049c7a342d5801638b416a8c0a87933d4c2318c0886533ab449c871b0e320d4c1ac81d30b1e15c42da85b3060e3a147af82eb17cd0b560058e2d0e2a147c6084061801638b40438df505aa2fe46f38061181637dc21584ab25be381216ac43f088237fc4b98d7884ff19046ff40619bee37a4005808706961c541ac81d31bce01842cc858f1c023814093c4290ad9018638d87190a0a142c03084d91c0e131c374894117fe308c083d3c90ae1018608384c900c237742d792ad1bc9041e6f3871b0e321414285810709b64ab46f281270e4a37ec3f3883d0fa5049e38d87190b6615c47be893f0df212ac702410792822ffc2b885b30851018638c8717098a13246ee92ad1bca01a403083f1286e1f9c173883d0db61f4c2d98dfa80c337d438d871708c629bc701400b810e1c6438a810700160f442d183290b32525432f8de70dba1a6c16880610af24bd484188371bd24c140938e070dee382a093c5a30e361c6428287170a161a7c26382d509b2250461293071bca4c9430c8e0280c30ca42cc87190e2a041ca4a8de70d360b441e885a30016021c38d85050a16074c6f68e9100c2136c70c8067099241fc0938941101639a42b882e50b764f941768ed480c30ca42cc8107292a074c0438061001637b40ba842f1a9a01748918789260a09fc9998ed486530f442d1800b020e018404387190e2a1c5c28581d30976214c1e48f8f1da2171c41b883b260a4b1c83f8e1909ee12bc6f68171085e35342b693331d660acc1678ed5098a3a4413f83290aaa4f5a27bced10a1612ec043834b06b22ff421781711bda05e430a8e908793041c28584bb07a2168c0058061010e07d41e484f717fa10bc0bf85ed10be1bac41b9083260a41fc0bc8ddc8bdb168c70288050ff24c1483f81791c5d13de25584ad1ad205fc70243c987a2002c08381f50b46021c1e484ab095a3ab46b48e050de205c497a8e2f106e4c1483f43c987a2214c083850b0976168c0058061010e0d2c38a835917fa24f460f842f008a0f240b882df03e62f742ca84f71d5a4e0c70244f78b460ee442f86eb0cc220e441b90830ede4a642f68dfe87931c5460f85a30a0a142c26d8c1b0992385c717938f10724a6429183c887a3002c0838061010e14142858ec507a212ec79b84ab17fa10bc27b862102e2136c71284c9183518867508f3706960d646fd861585be0af45ee43d180c23b140058107010e525432f8de71bf612b45fe8621085d002e0838061010e1c6438a800b0c623b146ae805d0c2a0f442cc94951bce37ec34d84ad05a2060c3bc8ea11e76088c9568e7887a3185403086311d8a002c6ae8033020e10bc043850b09763cdc255879d19ea1fe43ff8803260a4acc3c9933307a23cec71292ad1cf20b347c58ea08c2b01843188ec5020e002c21780870e2a142c36e865f09763cdc67b86ef09561b8464d8ea11e760b3c30a8dfa8cbf16646364631801618c411c8d4c8c63018400587190e2a36cc318865d8b3252541688de70d3518c60308107001610bc04387190a1612ec3188595047235a42558221136e35149ed863b1ac918c600586410c3f08e46b0400b820e0184043800b0b32525463692df0c42187c31882371bd1187e0438061020e002ca4a859918da4b7c30f86208c63021c0308107001652542cc8c6d25be18842d18de7100a12b43fc93050c62197437b8eb48cbb1c6c38c85050e2e142c26c8eb1098e4ef44f48d1f260e2fec99286191d5118c60438061020e002ca4a859918da08dc310c6dd1d8a37ec25681751c4a132488b85471f85160e2639291123d002e0838061010e142c25d800b1d8a3cdc27b8c351d421bbc2c184c91f8616b60bd8dfa89ef12ac2c180870a0a1c54285817f1bf61efc3ff87a3256605e426d8e250992514c9fc86651a39002e08380870b46214c0058ed10b5a41fc7178179001613da2d6c087100e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf146a481951d4216cc2da842102563ac45fd946109521de21e2c28b00163b0c09382d1169e16743cb8053010e108c193810b012a518474a806d0952445c70b419580163b0c09382d11d2a049ca4a800b1d860b446f48d49005e0a2c2cd83bb010e1c6c38c805d07963ac49998779101e12a43c9948f0f9a02042288e65032a4c941e243cb824e002c76182d1169e16dc80d404b8516002c761812705a252545a78797010e213c344804b257e108c21082d507960f446f48ea51d42352474a802f0aea36cc97843d1895214dc15983d108d234ec6a88d610b0635b42db86331ac911a638a823b185a303c2f885431e9d0f466fd8d5d1dca00bc02e891f09fe3cec41385bb0f260b3473c43cb80161e5c761812705a20a2c02592bf05aa10845a783c90a860b1a1e4cea51d42324c2db83c58c663aa2167ceb5058f1bc479f428b8516150c795428b824e002c76182c70d121c5438b828a858f002c761812705a23a74a4a871906961c541ac9461291e31ec211842108a6114436e8d591e323b8478e8ce7047635da145c7611e55049e0058797024e166c027850b097e523c025c45308a2012a093c00b0f2e0d741a5812703db523c229897a831f18647ad414fa0fe385a093c00b1d860d2c1ac945e820f2e446498f2681433ba426380a080c33bb47ab84c71e4100b6322802c80ab088411b8e648073192c9de933b0cdd00b6016800b169e166c282850b007210947728f1900aa4b7c0278f37097e37ec25786d90b6e0ca479d84d9098e040c5794055805a002c01c84251e323b945a7859b0776021c38d87191d42018473c93250db100e60058b4f1d86021ca30803900aa050425482b306960d6416f86890baa3a846fd8f1900c239e42dd8f3b0dd2160a030c21d1fa63fd479d85b71e6500e60059461005a166c28592df007100b6016800b169e191402acee50b6218f4776402d88e2002c5a78ec30b360eec38d87190a1600b42da932500aa10c4a3080611b660b4401c40618c8a190c7978f3312e61dd46cc4055801600b45a785b5209900b60058b4f0b3600b402a863d1aba16c46b2402d8c86002c5a780870c8a18f40308f331e863a0408385b312e6049c7ab802d10fe3c82030c00b169e167404387170b623cbc73c89731b3200b49bc8060824f3fd46d0411189b61b52083c21f1d01012e1ae834b04cd00e602784be8017002c01c84711c5a190c16a8ee88073002c02580390bd2049c0888ee50b1e35442138f4b288e042c0838eec8223049c02580390016021c75c8ee5076e15fc2c7814f271204446f88ef1058e1fe40c7902f1df1063e2ce85b10b6616d47768ef51cda176c32581d10edd053e005835306b23a54770814f031e16cc2da85c91dea39b418386e9044644320c7c00b00721c6c38b86370c4e3bb20a7ce950b1e021c38d871903a604ac2b88235126504ae74a835306b216cc2da8ef5079639b2093c04b0c8200e2088c7190e2a1972083c0450c26021c1ae83531092344c7368dc1051609d4542410582f637c201cc00b1d723ba44b98d8d0072041c77289e5024e354441a824f12e6363401c81071dca15e404387150e2e0b5421e81110ffa4a643cc883929ce37047e581051cda49ac110880909121b743b08ef8824f25cc6c68039020e3b94043871b0e2e18ec77682d51d3e10f4736811126321522083c595010e1c6c38c871703a6332c0838d51024e39b42da93ed0ae2122c6e788a71182186477641278e361c5c10f805b0a921e2431693a529623bb2083c08706ba0d4c38b8427029e511c2ea8e6d1dda0a0c5e4821d1df21c2474a4061843e016ca2a404b9dba002e0058061020e012c0958f01031e3c34167808712e6165411c82370442355474c8e71008a44a402781ed1e22049c6fa42cf8096002c782812b07a1063e11c82371aaa4b7c74c412b801638b42c78ccb0b1e012c0838061001638b4043871b06ba1c641a9850b03a63c140958f09079215c42d985b51e2239c45e283c51b220a0c138821f043a355474c82cf25be4e246e28f0d1bea1304234818e878b15fc1e287f9260a4ef477e43c9802e502c025800b1e0a04ac78485db0b4e041c2bf80611c5a0ee4043835d06961c5428582671e2a0f2474c93890e121e7c6fa84c11e1a12cc16389f510e634dc4f843c9803e0d741a98235043a355473882cf050e2422095c71b0b6241e2025c71b0e2e04aca58800b1c5a0b5402583c78c863cba025c00b1c5a0b54095806106ba0d2c38b8329009602a413383c7008a38ea1e3c63f0c3d0ca638d835d06a61c5c31380f90b720a02025c06100163f2c194804b079208e41e38d448793088403043c780d603f448d43298442360a167c06b008a03f49a081a9267104ae31e800b1c5a0b543218f42824f0acc36f4107801638b438d8715020e3b142c7812b020e3b140058ebd0e361c5c31a94b11d99041e005873880c3041c030800b024d041e030800b1c5a1c6c38a858f020e04ae3038ec8824f3af43228ec4820f163c00580611d7a1c6c38c81d30c6a3b342d88cd50ae101860058e2d0772021c38d87190e2a1c5c0e98061007a041c2bf81270b1e04ac21f8bf9182224e449a8c13079a15c43fc859d0b9216c42d98c0f0c6a17ac7ab86a10edd04ae093858f020e0184092800b1c5a021c0e9812b1bce1c6438a86930d36) (ReplayFast.packedGroup 6 0x8548a39153099a424a0c7c0070a8a068c2b48563021a189c3ae929b06860d1c1bf82871b450436295874f0a89001e0e38007031e06141e84007891e020c00385690ac6189c0e089d713c6283c23b86191e123c1c08641c18a4e07040e581c310f1070627d81c111ba0a7446344fb837a21e2247c083000e534c2ad85690c120eec1de845b019e031c0c7c5db10f1043627b921e800f15a42ad8007091a181a003c01f031e0f140868007091a228a0c7c5430ad2158c313848f091226cc0c789c4891f150c24789c909f6278a247c5690ac6189c2a1848f141e276c27dc5f11e9d123e2a1818e81330eec04c8429085e122404185690ac6156c2f583c507a21c541a5835d0016189c30382630bda13ec24745ed964a3cba2f5c10f0bcb007c00b933f00f5176e29388bc8133020c04c85db078a1c544e08527037a23822edc01f113e0436086807a8133020c04c89c50a560f442a281850e9e15364e0852711c102664d985690ac61cb430c862701323c243228f328133153493784f70a5a487c04c91fa8a9b061c78380991dd5123e4e0848f114513ee2f885f312bd1236244848d113d039e29484da810713ec1fb85630ab6039c04185d10a99039e27d83f70ac6156c1fd8413081a1794041c08301ce0fdc08784968a9b0eec2a691bf083246ea2a6c407080247120d1c01f004a068a2a4c21d22c513ee1fb855b0ac613ec2a485d123cd152627d83bb237a005c00f80e707ee0254207810f23b513ee1fb85630ab6174400b801f01ce0fdc04a83bb021e13ec8e183fd240513ee20183f9239113c631e883e81cf0fdc2b1855b0776039c2e884b3a662102420f8415237d12c6297851285ab0fec2038fa283cf1a0433840e787ee158c1dd80e70a9a4d242788fb681cf15240f384c501ce19c427d40e79f56079c07383eb0ce22772073c3bb01ce3eec16a84b31ed20fdc2ad856307764d247db85cd03ce1bf47de8fab099a05bc7b541e78ce2079c4f485490a2a27f20f3c6710ac615347dd82d50ad20efc0f384d90a5e189c7dc84b113ba18644fc41e78a9a0eec9a48fb707ee156c2b181e68a9b156c2b183f705aa0fec20985d11f5913ee9d589fd09ce27b2278d46f01cd0b5627883f707763e8416a8549079513c62ad856307ee0eec7d08f9d080e3e8c2e682d50a92039c1f7946f1f4a131c2a684f109f6267c4ce84df02de130a27dc3bb0ab6158c1fb8fa11f3a101c7d185cd01ce152416a83ef28de3e94263854d09e20a6c24886710bb64eac45584fb0a5e1d9a2edc67124e6259a2a6c3bf134627f414d84d912da14bc3b39273092115261dd8cb10a920b542a683fb0812352c1e2459d88263eb22a6c54905aa0eec658854d1a9e0f122a6c54905aa0eec6589121078915261dd8cb10a920f141dd854d1f423eac1fc8fb08a9b0eec2ce83bb23860ffc8ed4549877644846ab43c988fa23a204cc9c51366242c232846324b5020e1e483bb0a92020c04c84710a8615341fd8ef68a930f241dd910f08e2150c2a483fb1df1020e1de83bb077e13dc041853f0a250f261de83bb077e0f2423880830a82443c04c851285ab0b541dd85da8bcb17448ee45db8bb63e742008f9e8bb710341fd8fa88b3b104420291bc85ab105416a4581865e4c5a27dc3f7077613d49d980e713e213ec0e287668af322cc0e289a3053a251a2a6cefb0a863ca22a4cedb1e5513ee1df89ac879313ec2a183c889f70eec8e38ebd1d7613de2a0926e88d327a427689f087a31c5c295926e8797071424b43c987763b5c76c83c58a7e49ba16ac3bb083610248dd42c78b021f02145c5550abe182a0f3c3ef0b99065602e80311621016602c8c3e824f1a3c269410b808e1fd2043c6ed17c101c637685e4809708a48ca40398072309c2e28cfe8073170c2e08c00805b00fc1e7400b8e321c6c043800b0776166c5a7802d00963bf401c8e9900e23c04085932518b1042e73882371dba3f4c31d8f110b6e3c22038c04b005a002c01c8e991dfa2d3c04385b30b6a3b7478892a11ce100e6038802d00963bf40058ec305662d3c2cd808705a2013c7868df5095e042c780857718b216e42db8edd178a00e4788410b805a012c77e800b1d860b44786859b009e37d4257850b097e51840388b4f0e2e16c42e489811e1101c6016804b1dfa002c5a78ec302163a641688f0d0dd61b84038410b8dd21bc4038cf110b663c02025c00b0b361e5c1ae834b03ce1c54005859b024e1c6403886dd0d260a2c76182d1169e10841e9804b05aa0f22025c00b084201c436e804b05161c5438b8761058d01c6038800b08a20b52038c3c5021601c40ca804b0516002c7618127292a2d3c3cb808706ba0d2c1e5948f08a6099a1e5c2b30e2a12a434483d307964dd461343cb8476089469d8d511a8a160c2dd8d6c821701c40ca800b1d86049c168879700a6021c282835306b2142c2118327021649ac424809528c210b40368c0326220c1427d81a719f232e40a98b8e80e3002c2cd879706ba0d2c0388423064e21920f6c4c91c6901c60058ec3024e0b445a7808700e235447728421025501c6005879706ba0d2c0f681950516002c7618127292a2d3c159808709520f142108dfb1aba160c79d85b70b7639e41118070878b002c2cd879706ba0d2c0f3c1e710c90656145800b1d86049c1688b4f010e)) (q (ReplayFast.packedGroup 6 0x5ec70582db057232720f3c00703aa1c6c38c840707f63cfc76c85b50b1a15c20f1cf2b0016398475a822902ea38d477c936f0f1e1f2495c800b1cc2100420383fb1e2a3cfc76c9241064e36ac0f18f4e834716dc38c871725061b6c26283f3080e0fbc79f418f86a60d6434f83072601037e0058e6101be08a475a40df80163984115817f1ae101ce003839f04860a949348c850316394c024802900e63bca04cc39d1c9d024e2ea85b303f61742041c0070b2a4f6a013c00701be01ea00fc01f004e3fa421f8fe2804f110c22291c2803f48147f684412395001e30a8083000e15e400f80990126009c1c481a30cde14ec415925f033a03740f3888b2926063a0f3c29b0125068e00385790a3606e4003857901260a6c466863109f64efa041c0070af2007c0d18099077e020c48984ed09e6243c486852f09b605bc2474083800e15e40d1808308d21aa42f980070af2068c47884ed11f1020e0038579003e024c1df864b0a5e136c0a6924f24be1fb40f383bb01061e4c9df8d3d0cd1020e04180070af2068c04989bf131a124499143bb803e14bc003857907760ef20f3c0070af2024c1df801f0a5e136c0a6924f0f661f7426c869f0c960eec35481e7077b20cc246932e83cf024c469882511ad007e003857907761de400f83bd03ce020c4df84f3136e20cc28d932283cf17641de809303ce001c2bc83bb293621b428d88170cc614ec29888330791176600f877903ce1a7c2ec80831d5517661de84eb82ce137a260c5d924ae4baa1dec01f01320ef4041890a877b007c04981e7000e15e4350949b248e21a44368819102e1304275851b0a76198c2678465077a23a2275c01f0ef2001c2bc84eb09da26fa331c1e7000e15e4049949b10da205c00f86630a75130626088ae8d431a8445786a10983001c2bc851b09811a863bc80070af2079c35188b70a3606e447c401f800e15e43c98519003e1de43b4878d0d411e4e003857907760efc7cb94c10c611e36049848b117a0a7c14d888a8ef3001c0d185788dc71a0ca6246158126026414e89048a63001c2bc81b90cd113060dc88f083cf024c14e894e8133026400385788133146c37186150352061c0498903013223e428c88ff0e2a49bc29888f107161304469409983521b8c04c81e711fd1b8e0d481b50cd215e2248c3650fa9024e00f86e3000e15e42488093077610ac245851713311b8e00f80831329124600f889a88ff1da441444758ed20a7a1dec471092211d20e0d25f10c6493c0e0949a835b13347b340258a561d0a00fc1c5003e06b43bc401f8dc607242bc8027003e0ef41dd80250cde229c079934b111e11fc30e9025092a1de4067845f0a32181445e4779839205842bc47758eb60a7a383c3990e0d1d7619692148dbf0e7436f474187364a2239ec0c304c11ce63a892e48e0f0cb484546e3838a222c14c88848dc308ec1188f7e8d5f26c4114822d042a4532234c46909e6139450045ed873a1d122f2d2190c76483a2b4c00b1c9239042558e588ac7002c98d410f86ba043a23fc88f01c621f223cd0e5043e3dc223ac475139211fc4d9447588ea11e44d7455b86de17922a6c2531fb512461de83bb0bd90f6e07f807a81b303643dd83da87a31d4414f410f8016098a02cc37b294900ce4e38990804f15a42b186270066009c35780070af2020c02c8615039a1534245863080b300cc01386af000e020c02c810f091613ec4ad410f800e15e4013803300b2068c35780070922158c2ad86af021e173c90940598c2a0732019c0270d5e020c01986a911c2122c43c4033838a001c24a86ae804f15a42b186270376001c013857903461cf4246876a804f06e4003857903461c5c35783bb077e125c1e8852f0a661d04a60917723da473c91c80332452484c0c0817502f6469c8689073004e411a019c6af08e2001c2bc853b1056497c8f683bb239e109c7df8033010621f444d8059249d1abe003857903461a8435746df86ea3732357cdcf0106001c2bc89b308fa1abc38b86a907a22382357c0070af2068c04189bf0a5e1cf44dd84ed24191aa6003851b0af11a862b1855b0776173c2144671a00e25e2337c47d114d009e2b18027003e0b9c400816d1a7d068e0d1866f03ce19a2337c099129a0a744d481c5013222f20d1c1bb034519a628d851511d9198e242889e8cbf120c565465d8e9a0a7a325c52f077e059c3c64615830e1852025c22d009518c628d851711c9187e005935a8c2b1c5c6f145f38276123a260c141098117b6062845a89fb04ec4a9438b871613f22f5c381032d17961969138878b0dbc1e245db8d060dec16f44c187760efc34784c089fb0d847928f30862f0a8418b86a705e513ee1de83bb0c0a031c22f44f7899a4332247c3bb077e12f2246c71507a3061493743c5854a0cb416f420f854a0cb40e5c3990609068e0d181b9053a22120e0c14d0d3e137a0d1c1b91135063e43e88a725d6223a04cc5190a4e001c47a81b91165005e3448950800f071c0418017091a179400b80070e2a0f1200bc3bd000e0eec04c845b004a005ca698605037a034204cc0070e2a02642f284f68133020c44f81bd000e043404c85450a5215a42ad818f0c160dfc3938ce9002e009406983bb0856068c2b1818102ea173c3ef900b09fa158c00f82610486083c44288af0452) (q (ReplayFast.packedGroup 6 0xd4c73c818f1e761bdc7be85b703c63cca0d6c00703aa002c7268ea10e361c641a5871506b251ec2cb82db1bf615c434a869b057216ec36e84a91e76160c78c41a39b32152c7974195801608b41108e3880ff000c198807e82ff002c2bd85771cb105e611682151cf105ce0ab8253225e3c72091c50b28a102260058d4104a6358203fc07f024602220abc5631e09048e0918157078e3c020abc1230c8a43ba08bc00b02ae045c728415784a609446ce412381ca1c6c38a85930c110396005835d069609842a5810e811301fc00580891c9a3c04762858701ca093c0918d5d082208ac0ca8ee482470d741a5800b04c2093c7268587007e048c73c821525fe1f0c95e817f1e3237ec20687be81cb01fc0448ec51e02442403f808901ca002c726822b1aba05fc6fd8ec50a163c6425e84ad05323152072c07f01123b1478081730db23c6438d87150a164a2c72d94df1e6e12ac5fe408982e6000c0058645022608b462c8ebd0016044c38d87150e2e05e46aa841701ca093c3068f391cb610f41368f0d0f421fe494c862d1072055c0448f110dfe068a072c4170016044c01f871b0e2a0394416843d0f86181c95e85911e1a1e7477e417982f21c6c38a81ad0aba4a2c303824f087a313c072417980160d74287834b0e2a05e20d6c1ad0652001c02083590a16026c96041ad80d60ca20bcc45b18e1048e003804106b2142c0ea817f00de33ac0bc8123016905ce03f81730c82190c78041a39e2218bc73841738c423c1208bc2551afd03ee6b286371ac101fe03f80028167002c1ae834b04c6142c28284d91aca3c8403080b30812315a06fcbc318f231d2059c00b1caa094c7a1407f8e2a1c5c38483b30ec5000e0058e61022e3be403f8f3f0166037c70581731db2161c79583fb0f7e1fe498280031d1a01a439293bd098a07ec07d8f668007045c77c807f1e7e02cc79580df1c16002c73081731db2161c1fd87bf0ff24c140018d71095a142c25e9335034644a471a81ad19e5000e188800b1cc208649998e8d1ece000c3174173800e3be403f8f3f0166045c2c685d31ece16ac06f8e0b0016398438d87190a0a142c79584d9098e079c0b989b9101615c417285b51d1a08640348d7102f238d417793e483cf3cac0598ef9001639840f382151d1902ce03f8f3f1df2045c282850b01660b3c38081fb09b23cac0f6840905950b3e03f85d51e7d07b671a8f6706a60d640f38e8d061e0bbc5f540fb8e321c5c06cc5b30da102ce03f8f3f1df2045c38b80b3098a07ec06c8e8d1fba301c7b98c0281b3001c08b8ef900fe3cfc05981fb0e361c6438b80fb1eb616c406c857103da270a0fdc7011ece131c79541ed898a1c6438b86d11ee626f206cc5b10016398438d858d0b123b6406c8f4e83c70a0c1c640fb8c2607dc77c835d06a61c5c14180fa816701fc79f8ef9022e2ffc0598f5b0b4e05cc40787d10346423474641a38a0a142c99a84da82e71c941f98e8d00ce4cd471a40b3800e2ffc03f8f3f1df2045c0058e610e361c6428287150a1616c44978c0526fe15c47b185730b1a3b640598e0b02e6201c3928e8d266a05fc27181fb0c5d05ce01f9299257200b433581e480ff3be40058e610a0a1c5c285857b1e56101c0d18f5b00fe3d9c26c84c70dca33f40b9861907d905ce005822d1cc101fe08b800b1cc201fc10d82331d1a44a46b8407f9df23cac20381170e2e01fc3178e8d1efa15540b986d505ce0bec0f68e6e82e73be40d18f5b1e56101c0058e61022e141428584c509b61c940bc81e3006235c203fc4070b46002c730857b0dba1bec2e38f63107220dc95c930500fe41fc70581731c69068e77c8f2b080e168c08b800b1cc21c6428287170a16068c74685b9059e4d1417c91290df61b6c6b88f63098a08cc75993a910bd0b3e00387190e363be479581a31d1a4c942dc81d5080e16fc282850b1ece136426386e519f21c2c33a859719e63b642568e0b01be2ffa0d1c407001639842bd821b00d2068c7b38c5327524ef20d1c0690016398410d84070b4615ec2db8f7d0dba2024100883705ce4c140d141e38016398438d8715100e4ae4416824f0c6618247a74117822e3cfc18182cf03c635c40058e6103be3be208bc303059e3ad40058e6103c635c41a583591e560f2408b8f6305ba1c3415d8c9f08123be208bc00707923d9c0f18d711d6a3cac0058e61045e00c438d87190b160bac2b885b51df2045c74642eb87923d9c0f18d711d6a3cac18182cf001639840ea8e8d05d64b544c582b9082a382ca3d8ed88793001c1818eb50016398438d871906960d642d983bf03261be41f785711ec60b7415d8986859f3ad436e82cf077e3d9c3748f2a859f0b3c79543039df2001c1e481d503c63ad40058e610e360d7438c834b06b20c0c79f85b50ae2162c2c6858919b63d8c6628f4f04c60aec1298c3c86070f240058e6103c635c438c850506a61c5c1ac850b06060c240ef86dd26890c0e0058e6103c635c41e483030dce077a1e4c2e71d6a002c73081e31ae208bc7468ef927361f3c18683411e550efe38c87171b3d0eee5ea8bd706362f820f1c1e31d1a3cac282850b1df2079c1dd83bf255a13621dfcf2b1df2079c1dd800b1cc23ad411490091ece0ef62638bfe87773be47958eb5001639841a5850506b2142c71a84db0992) (ReplayFast.packedGroup 6 0x1fc16e805504a6043c61e402d80060154018803300fe002c28785050a16392474e857b04623b8406f935d10724ae497b8df728f63c8c059946503c200dc31c854b007d000e02a8031006601fc0018ec10016392474e82310af61c6438a8ee101be216c9ae82b3016620e494c92b9005a01dc254869b0b2200fe1298f1c80070154018803300fe000c044857b01be00fc7488eb90462168c9ae8839106e20f495c9305061a4bdc83f83411bda38640b88d4c807f037c01f8e95045a168c2bd81f526ba420c6a488371bd205c4982814e81bf1c6428287170a161b749a28106807f15ec38c85050e2e142c378823105ae037c07281f51de203ec01f857b0e321c5494c92b9005a01dc0f284a905661a6c2c882531dd103962bd87190a0a1c542858d511ad2216c9ae82b310724a6495c802d0f4201dc254869b0c22164437b8d6109b235b42fb84c719f5037e11880df01c903ee41c8c531dea1bdc9a240e5a776041206fc23127760b5c378857b0e321c5442d935d056620e494c802d095205ec702869b0b2209fa044c00b0a1e14142858e411c8a168c0058e3d0de208dc0fa90831a8205ec6f0405b8a863c3202ac033188e00cc02a85bf1dc2331c320899280ab107c20384191aa23b741938ca8806300cc0448c4b006616fc03f800b011201541a587150e2e0d64285892d1262301460380df180603ec16e817f0e1e2f6434f81fd06da00c42b68661097603945d8805b001638f412986451d4a3a6422890d880b7002c15d82b51a8238e42d2805b101218ec10088390e5e0e442a9886f04821fa2018c17f00aa002c7568d691cb23a14018880904ae0b3207dc03300fe1c5c02a835906a6000c06f8c030dee0c1c5f2865b0e2a03ec3b38bf10222039414d8bb082231c5460283670e2e301c001850f0a8604443b681b516f50446291871d17f217a422c40fb8e2a3014001875f0a32300206fc03300fe1c5c02a8715180a000c36e87630ec2070c30b40ab86263b4a047c5a5220d0226019807f00060d741a9805501be03940448bb10522023c0558a5481130d4c1ac8175060a0154282850b01f6044426d8359008e0d4c18287190e2e142c36d8555011103ee2df85050e2a1c5c285810709ba03ec387876117de30bc61186450d5a150c78840fb8a16141426e804701ca16fc005871b06961c541ac947b1cb60b6c0918c9701f6045c229815702e64e1207dc717175a2f045dc8bab0d5a068a06fc07f06a60d64001803302ea0c1402a80df0222311c07d41118a0a1c5c28586f7022103ee38b8c0706a60d641828be50a0a142c26e8cc117fd037e03f835306b200cc0ba8305001601541a587150a160b7425d80df17ca15b47568e8505d238ba06fcc470065030637b861126ae12f2059ce9d05763c8a050cef105763a52044d44107cd01861768e12806700cc05087150e32000c03f80c103ce002c1ae834b03da01842c6858904c6142c25d800b0e2a02cc04480fb01be392472c8e41082a15b207dc50b09761c54756818f0ad9037e06f82531e3a3b247a384151fe1037e5d88bab05763b4420a8f22811302cc0058d491a8202244b18d688167002c0958d4904523502030c0610aca1742030c0070e321c6ca2386fd0e2a15c42da80df01ca07ec072835d06a616d4141850b0a0a136438b80fb0166375c920811702562f045d48bb90c360182095c00b045608d471e40b38b6a0d741a9828301f61c5c047812b178602ca06fc35d06a6511c14187150e3203040f3800b0e2e32c406f8ea91caa3c847a98ff11d9907b638a8f1f0005063e74e8e91082a3522060c00b06960d6416e87030ba90286019807f0006002c38c834b06a61c541ac817502f60b6c0508041021233ac182818f018207f40f3c7031d7d0306285850509ba002c1ac834b05b6079c11080c11c923b847108e7503da3c9a110c00b1c7a385c7328eb11d2a07b60d692ce81830d4c1ac8305001607b47078e1d1c2638c40d68069018107b600581ed1d12397477a81ad0b5e33ba0f6c2ed099632420f3c00b1bd237dc6f28de11bba381c114806501810286005835900fe0d2c16d80030e360d7428787150e2e142c13081fb022e079c0f68795097a02842c581fd187a31041e18ec11da212bc6f641fd801607f2050c7150e3607ec05041fd83fa38f472c82bd1bc1028638a871900160d641a582db0a1612f434d80a10ad207f461e8c45078617c476441fda61e0aec15f8de88143001c38d87190a0a1c54285896518ce15c42f885b309b63c740508c6483f7162430441ed8a161414287884506ba0d2c005826100061c5438b811703ce1e5459d84bd0a4231720f3c45f08ba163402383e70a8636fc25f41e38b6a36120d6c229042a39920d1c00b1cba0ae4703418f8dfa0efa060c6e925e500ce03f80030066002c7268ea10452063c76281ad0182068c5ec40c1818200ca0c7c00b1c9a3a84114834b06b2078c9e1818e83c7002c72682bb05723cdca3d8dfa835b451477241a3857216b2060c00b06960d646c0403380163934750822906960d6406082dd1e6e0aec5ec8033031f002c72680e51756094c12881a28183002c7268d5d1d4208a47728dbb00ba24bc0c781ad1d8a03046fd81e31e7605bc0fe41e3800e002c72680310e361c642dd85710b220b1c797418f80163934750822906ba)))) (q (q (ReplayFast.packedGroup 6 0x4ec97489250986152c2f541d596360a6c591405b8a32016c53141d3873a1d54144405b8a32146c0dc8b328067358c3cb801680631d3c13f402386fe1814955401d83ce15ac2b281d503ae07640e9802303fa0dc49a782610bd200ac108803104aa18a41d6805b006603fc00e4033806640c41379178806306ec018421183ae076438b839d06bd00c601888b911f6075c0e9837104c2031c29289d48063149c01841fd804608440fe42558e2a4012108c295053a24720fec02312ee0a4c495402383ce075c0e982110046225c0fe88d9051a0fb412a428d932e074c0eb81fd0a4a236212ac5271349008e0f381d50e82008c38b8f548423079c14e83c90422074c0eb81fd1189094e1d2835e84230a74293894b07da149449b41fd86fa1cf20f3c01512b20a7448b41a188f208541158f8081e30c4c15082c080470e6c1fa401d803a008c0d080f083bb0cd410841cb82de137a0d6c753051106560a982ec82f314a42a24117a072433415f9084802b00541cd81c5051a220202dc1c5111900ce1398271202d00c60e28874802b072c01881c50376157438a856b002a008c0688609022d00c60ca855d0ade072c38a80310d2a15ac1b68f63006618247a3864300b500ce0ca855d0ade072c38a80310d2a0db438b87611ec500c60e5803107c600cc0ea81d31d1a085473040338e2a00ca018c3b3032a0f8c0e5834b0e2a0ed401881790067252c28c894280631c540ea856f03b2079c37e8307035a0a64491892703fa00c40b78032835b07540e98955122e255c18a81ad1c7906560e5834b03b2074c0ca81dd06720ed438182dc83bb072c1a5871503b2074c19b82db028236ba0cac1cb087605e60ea81d3032a05e472641cb83ae07640e5837503b9072e1298255039625c41b985271191072e12981cb04ab075c00e81d906be06141b7807a83970ec41b9825303960dbc0e982550a990dbe00a802302120342129c1cb06de0ebc12981c5110d094e1b98015004610ec12a8253038a0342129c1d503a6094c23c821d1f9d0dbe0eb81d903bb0d7c0e28416839700ac93c836f08760ebc1d88441088607140e9888702ea07740e58895062a440a221c43b075e074c0ea856b0aba182442b4441838a224221dc1c51101105e00a801d00460614068807a87eb075c0ec8371269e4c9c1af43ed8c0a0dfc9a743e38392071c44b81c707930a7444041cb83aa07640e543c7891215121e1cfc920024442108c16704210efe3409264877b0ae441192f6871b1da494d436d92de25543328970860b0d0c182435388ee11ba1a0c68f07e90cfe125872b0b1200fa198c48508fa2b32194cb0516121a9455843278bea29c42f88a7c861f149c577430d850e041414043038c0a1d8217dcb3124962cb217cc2d51f390bd617a82f9046e08d47bd42f985ea43f411c8f7085eb08a475342efa7c200fa069c019001e034a176c4e91bbd0bae5e7819a85af0a9419782de859f1814533424b84964f1a097c12f032d0b3693092ea8597162c94f42c780aa1d1a161c6c90d8600fa15ac60512fd020e12192a5050249dc041826085471d3c1bd872684ff14ac3a380550e91097632892ea84b7096c12e835e84af0244045802884a31a3c932424186fe403461b929b0bf600fa02ac5b72536177402a42218d761dc2109c24309724a22106c529251d080632686f70dad07ee38485d483eb01345d983e90b2e1caa0f6c5df013e10ea003c007058507960038f8883c3001c69841a3800e2b520c7c0070ce905fe0038f7682e7001c7874171800e2dfa076c00701d9055e00387e0829f001c5e5412b800e318a091c00716f904460038be8821f001c19f4107800e0832082c00727b503ee003879081cb001c35a40df800e4a9a05ac00729a102ce00380b48143001c4da4089800e138203fc007266d01de003932480c3001c3944055800e4b8201fc0070ae100a60038028806f14bc35c87428067330c0308e648063002c7588e5d05763d7a016c04707c5000e001803300fe002c11b822d1c79000e003802d0006015401881d5006601fc005871b0a1e1c64282850b01be00dc72285a3007e01dc04485bb0ae221042b981fd26ba20dc982907f1d66383c0b88d408113142c287800b0a0a391401f84d917fd01de018802d006e142c287800b0a0a391401f807f0066037c00180550b7e0d2c1ac80770d3e136467c8c9d27821c3a03bc007006200b401b850b0a1e002c2828e45007e00cc2d183b900fe037c001805503aa07dc38d871906961c5438b83591cba16ec9a28571108215cc2c982dd26ba39444c28ca11946327441b84db0d8205341098c8d12420e4461e82f50bde0a8c3b7403f8016131426384c91cba4024707403780fe000c02a800b06960d6401b947b05b62f64003807f0062015438c871b03aa000c01b85970ae251ec28585050b761364016803f077a3a5415c8df0807f068c7584037800e00cc03f803101be000c02a81d50b7e1c6c38c80370b2615c42dd870f180500de0058359069601fc16e80330af600c406f802d00aa16fc01b8ea51dd23d1c2d1935d057620e441b8c9f25724c1438781e520fe000471483f3098a402201bc07f006615ec01880df005a015401b80a103fa168c9ae8837107a4c14186907f007e05bc70b403f85760d0471781711ad100de00583590696) (q (ReplayFast.packedGroup 6 0x154c06288b08c270e241d587f10f06126c932865b0de61a7c26e814d05d517c62a9831106360c844c78deb1311143e0dc88b488db06dc28a846d037222a2236c1b70a2e11b40dc88a088db11b40db85650b8e143c13fc715076209fa2e3c1b9117515be0dc8898828f126c3478147097d11b626781b7037222b2235c5530ac506fe3b58472835706dc2678553037e11b40d5846b0a3227ec0e989a088d7280c0e989a68357159450181ab071227842a98a0908fa14ec2b7882b130620443d4861308d515962a985190ac706e4458446b877211aa236c4cf036e06fc50685530a32282a0dfc563037e1d344ec846d03ae27da236c5530a2a282a0dfc56308da276414f8975053626ac0df88be88db158c2b2846d139e0a7c14d896888db52a41c0805708da1ae45d981cb0bd515961c080570aa6159428a89fb05ba26822b2c9e705ba266a2b1c5530ac61d3428b8a0a8ac710f41c080570bed11b61db83b9237906de2a988f308da158c4618565036d158e236839708da154c479854b8772158c399886b0f0a239c23e846a836f21dc0db88da88db133c47789010a5e11b446d855311e6146416088fc88db24042a588c30712154c47983b911ce11f41c9853b08da233c41580dd074a2044235829b0c264a94465454b836221da267c5f110ee0ee42e384cf103a1e1c30b85f10c2a152c46d45c78be2185446d855311e6146447e85c711ee1884314c9010acb1594473462187721d348f645c78be2185446d88770aa623cc28c88fd0a2a23ac35388d5024e234419085c70c2f06c446145c78aa617c4479861511b6145c28a88eb11c6146447e85d929fe1fcc40b85c70a7518562f881c510ed152e2f8855311e61454475851711c6146447e85d90a960e2446a812711a23cb447b868124e60a6c46545f18aa606e445885f10372145c45045f78aa617d44f5851d13a117d628a8517139517c60dc81bb0be2154c45845f3835224422f8c8990be213f414d88888be3145445445ef8aca22922ecc36106c623442bc88ca8acb11f42b241ab922a06ac45d45c788fa239a2dfc38103ea17ac028815507d2164c1d645ad884a479a2d5c04728b1168644e847b11490e4e1c9856e8b0b10d401f44b58fd612d22c1c5292731037e06f802907be12f22bcc68f24e515c63ac829e8acb0ee42b2456f81c611b21a8c351069200c22b6c3a5006115ae30c8ad08ad30a94197884c88db0ee4236819c8abb0ee445288990aba159675186191025158e30c88e68abb229423b88a08aa7154c0e3829d1105154e0e481c71131153629587530a89152e1dc84d182a6134440e87b912f114c6353838f02a61682287c90109f706e445f41a781da069a274cb81028e0de4725825905b5035612c80d489c73a1c3478c30844746bc7e0822322e913862fc803e85ff0bfc6568d210cd634b225cc4cb098e427a247cec30d125182246c48d1f2a086487d448d842e088c7bc4485a1d608bc8a54479869a49ea237c3a5251111a63a980248107427c85584c72145005600a80828583005416042dd802a0b72183c015060d095e00a82568587005416142ef802a0bba02ac01500a9090600a8240806300540184073802a01ca003c015000d079600a81e4889f0054329418f802a063a0bfc01502fd05ce00a817282e300540b840ed802a03b2091c0150245041e00a810681f7005407d40e5802a039206fc01501bd02d600a80b4811300540444443802a2102030c01500c100fe00a803e8053005401442d180a60b42220c22b1f1910ee10f8f7e803b08741148f6e802b005414c801c849f12bc096c03b0259005600a892b049e0a6c48b4015802a093e127801c882f0dec34c43f5842e45d21f7d1af22aa086c88141f983f2405a1f6c17b0bd5011603780450b32187a1f1c2ab297104b608a812c8793140c28092ef1ace397a1d8c1850a5e126c2268832875f1c341f78712875b0e0439542d185a2402a0d2c415034902ce02d8c288143056c050404b8096044a041c39f04860a04102871506fe020c05981891ddd020e1bf8715073e090c72992c901050da62978368849705346de41d58a2e07549d381b914ad075628a851b03aa2cac0dc8a5a83ab0ea40ea84fd0752092a1b9c29b1495096e005825a832b0e3c0ca436f830e35ca16ac40905a90da60b38f648203002c080435d86e23ada1abc3990eb9049e1bd812682570d3c095433f8016512a110c753044107b622781ec867317f45a2417f82fe0a7a184c3791d250b2609e82c885f70d5c6cd42ed869a4daa156c33b211d04ae1ae812a8497075414d81b9149507561c4805b0a36231417681d50fda1fcc92f8863102e066c0ce824b029a0374596897916420bec3a68681066a2cd42c283690eee2c74309869f073e49f4184870f040e0d14156833e85f7146c29b930b05f507561c4833916620754939868f1eba2c7a125c49b05da0e2402d819b029a092c345836d87ba12ea125c51b00b614dc125876906731a0493981d48497016c28d824b163a4bac594424b8a5e231412583158e6e4e62125c52f25b6092c16143078a5e0b0c3a342ed8a36016c14f81d485bb14bc160c375073a0b02163c2ad0cb10b063a882c70e710a363408c9884ff04ec2f54211a4e61814067895303fb525413241e78e9a015a0ecd24b256e4a520ebc6810702) (ReplayFast.packedGroup 6 0xa2028c37d028e14bc028849b028a04ec0cb80b9041713cc26d412f88fa120c56c40fb852a28d2064c6cd09d501568b182e9232501460a38051019203ec02a84de819314dc0288d15092a032427d800f011610c4215858d07d1032624c80518416051c29787170a6e01442ae856b025e1b0c36482c3077e12d41d684430b32032424a80cf04c903260c285f10866143c04580c904c904be07d81a90a5e0df469c84dd2992128425180c90bce176409740518a6e125c2ae80510be24c7a129c7170486094a2f8c0cf0c0a11822f7c3891eb904de1be8029019204da2f3c37d019201fc09bc137032d126668a820b159e1262105c1470d7234e410580fb0ab9126629b876b0932197c906420b83521ae4297871706fa061426e94c909f6128425180c9032e04dc014807f014e07bc07b874b06be09f40ee820a8bb307bc07b874b0c4a0efc93b40fb82ca057406480fa80ab13ec0b2852f06fa1b0c3648055077e079412385bf9a8e179a2d0c3bf04c915ae2fd94870759158e0ab810e8087010c3a44147828e0a3656481cb853a29920a3c1cb0ac616842df828d028e145c5708a9915b20d84190856a8b8f3d3451b45bf83964c7a2d0c1cb0afb145c55d456f8a322c3a27dc37d027209dc27d456d961619ac54f4563a5c6072e29b856324e60a7c4a987690dee072a2b2c6030bfa00fa2b1c4fd0ab914e629c80288abb146428a8af8873b0e7411145538d0649ca169c70b05a61c422a5c5c90b9600fa0d3c3a3034d14e603f94428a1f0084251914081570d8405544f382ca13ca27dc197019302e4064412f814e04ba216c49b085913ce0ae8028899f095c2154441888243ca1ccc3992229119e78582f10bf203921e8c48907a610aa0a7c207029d0ac61bf805681930324014425f82721a0c19d816b04be17aa0b9c11507a1046623683a50702061438a8e150e9a05cca6394a90ce619fc1458171029e1a7408c82b126ee17aa0b9c3810e9a531c78981730ce6119a236c74d186e0904806846782e21adc40d43ed8e9a09021e8c159000f0b9400343c58d6205c21dfc6010bf600fa1dcc66d09210ede2be86551cad0e7611d8e7286e31224619435d8e324b22136c37704cd003613683e6800f001c0064353800e1dca12cc25905c50c1e244854c823b150c8e740f590ba047407a82b0859f187407192eb0f6a0d4a136c013094d07e619d8cbe80c309b40308a43038706a40b0406180c22bf416781c303f21d441db4061837a01820fcc1c307720a7c1e2406180c22b041dc81c306fe0b3c0fc856d052a2a320fcd41700c30ee40e1837f059e0e741e880610ea22bf452e81f9151a0d7419e8ae9092a2bfc19b847d0b86485c6d385891dcd07e61dc82cf03861d440fc426d95fa07241db41f984da06641b8839d076a297457480f70666038c5578d8f03f10b3e58182cf151a130457442cf83860ee41df83b7059e0c1a0e1cb01077e0edc0e1851915f90f861b391d324a61f521dfc3bf076f0edc56043bf944e146c1df42cf84860b3c1e2c51715b90efe0e48afc877329dc14c8a5c876f0a7452e430783862bf2062c52f09361c54391929b0d160d0c1a4830729ba1d22003c0c50a36001a1c9c6890789094635e86b3007d03162a980c504a226820dbc36502a60baa0d5c3a10d8a1d2a078c4a118b5032e300872a818b154c14e8944813f027c0144007800e154c2b188f2800f032c28a851911d623f4078875711b618a4065851911fa145447580f10d02145c47180c50a72079c003874d068a0d0c47388c31e263c2c96e83930bf2233c0838171103503c6065851911fa1454475851711c6031447b84f509da237c477877d1a7a38ac09288d10cb606ac46d85d9064206dc1b488d51da61f5c07841b7819623dc0d5862911b506ae06580c50a3223f427688ef03660b744618901072e152a065c3bf019606e42f740cb89f6031428c8467019611b2097c3810bd604bc09b802881970e0406581b70e9a531ca5481ab0b7e11441f081730b921adc3888181086106ae1db83b92381032e06583ed00a30e0402883e1035617aa1f6c3ed01960edc1dc91bb037216821f6c0cb0aa606e424b40cb87da032c2fa43ed8a5e128c0ae84da8197032c35c80bb09bd032e29783ed0176136c26f8509019502ee0b280bb01f705bc2f540cb8e2a0614297851309421b2407d80cb099e114ca26842e899f17ac09c86990bfe165c69a43ed811602ec1f640cba89a10c205dc0bb019600a202ac73700a912d62c58589075911b628a89f288cf1464233846d0b8e0e040f381d70a2e2762236c4670a32171c3ab81b903ae1572235cdd308b5119e28780c508ce13d40dc88330a2e22841e9889c88cf06e445a81b909da22b20dbc1b713fe13cc4f341b789da13944f740c588d61464062405180a251eca2c83ac818b03140db83bf837615ba062c46b018a06dc26781a90372145445683bf027622a21dfc8bb1152051c1df846d10f6224c1b094ff15a21fb43f9925f102e3a0c29d8467114911b6454814711260c8445a446b88d606da128c1c5116106ae5d983ac818b06dc2678553035615942368a0913f6282c2f9855305ba26841c48a070be20edc0628125027627ac1288139131109461b08667096a0eaa062c553140e0b744d085f10a5e17ac06285f704a2184c1b08988818b))) (q (ReplayFast.packedGroup 6 0xa7458e446781aa06e428d8b4281ab119c5414049865e0a941bd8185027217ac92882db0092027406a467f82ce1b3c26f466f83720d0429c4475836219bc23a81b3150519ce2b08ece81eb1c5c0c38b99048e03d2337c1b1036611d41498a5280ab015485f4475836211d230ac37707b516161478b4089a718141c34245848a510a23ac29508cf0a7452643ed852a2a4a1edc33b0d120ab426987130e1a0aa4765438d8a5e26b21aec15b1e690d5e230845d07ba16120ccc1fd03310d16009800f02d907f60fe86150d8107f6206841908363e8a0f5cfb325a6101c7d44199a78a3ec20bfd3cf18d21a6a07fc2ff2371023637381ea802b03fc1c6837f002a05fc2a980c70c0a49cc14f92770e0a19fc3ad826503fa07cc04681b10306053464186e71b7a2e5a00ac1c501fe1cb41c68475002903fe0bf80ff03320e341bf8605018e49dc14f875103d731cc1498bf483330714671417f838a005207fc1b1071a0dfc07f81b9068a181414f92e90e9a34942908b7481ff03fc1a2838d06fe031c302927706ba0d5c1b2838d06fe031c302927702fe34646458bed03d505fe1b2838d053e0ea43b4837f018e181493b829518de1b8c18d819905d605340bf8521190d05fe297817f27310d5e1c6837f018e181493b81b907d903fe07f838d068a0a7c3a686e481ff0d5c1c68d2f01fe0a546454357868a0e3414f86dd07521da407f86e6868b0ea400a40778bc601da182c34506090aae155813327290cb619682a519b6173c9e985b306ad0e36374838d038a31321c6c1c50dd21b621c3c37b02d60e32192d3cf03550c663a68f1303ce1a04785834506864b742fc8107007e1d142d8870a862b0cd47898466859b0ea43378325195909ce2ff81e4833306646448d1703d70b341c3419d869a03761aa82a9061900561ed801503622e6a00ac3db19a2037468781b916ce0d9414a8c7d0536317c00a8cbb033a0c64606419d95a2186468140dd87b619cc66883890e2a06e45b383650d3a03fc2368cbb1a162fb43ea81b705d61fb4683814d24be1f6413981eb033a329406e83148d3b0a5463e467387b6334414d8c5e862b14bc29082a11a0a0c5433943ed852a2d1a1edc1b907b6149434e4015802a037492e83ec8d3b06e414e8b2e821f0dfc1219277074a1c5c642810f0c4a188c0f2466fa23e0c84613446f87424854845866f0e9504c6098813d00510fb614e8c1687b714945ac435d852a2e22103c6bb0d3a0cd41f685b10e2103fe12183a506fe005407f80eb07b649dc316835d077e05c4103846e8d17126c34546e985360a745dd40f1858603c2373c29d052a2f42372c29d18551b8e6378c8b171206de18d81b6870f53fc1d5838717110c961928bde8db30a645fa46d383d200a2018c37b00611ab635689788247048c3a546a58a8646521dcc6a507711b461bf872b1d0e3aba366c37f0c02162c39546c1a38a480c20a8fb285f34cf425982f88d7b163c17146b78ea6530a35ac6b908d11ace12480288d5b1edc4368e328d5308ac89a45f586ee25721a3c2490be90b7e1aa834705bd1a862928a1c8d2318646de40598eb60162345d4df018919d61b1836114d119ce96d8f030509181e7518a728beb0e7c99440c386fa030c93b860706fa090c061862c8ac703a4075802884e70e9429794bd0e8e1b0c312871504860dfc0f583bf1eb107ae1bf83a504863214139802b1ca617a405f92550e56043c0f5867b02e109ce1d282430bea246492a80bf03d6158a138c5f11e3509be137827304e24052337c5b918fd0e3e5c38619171509be8b3826f204906de1c781b689c70dec27143b18e2e0ec21d9c03d0f490bd61d982f487eb0fd42ea46318c8618c205dc15d017513a61aa84e88baf16242eb43bd8de20ef2336c33b0dc51776028806085971be416542ef8bba0bba175c38905d50ef611883bc80e308c4038407386ee01ca314c37b016a1c9a21cc47d16a5093621c824c896318a4258466b942e130451146699522038c576405180a2199e0dd8160843b08748aa821f1f35087611a821c8ccb2b9c331c5211445198687a81128cbf41ac11290508cb74c7c3ab92e28cb308e4115913e8caf0af42578c8e811f0894047462f8c5e137a32ac6510b9d194e3708fc089631c5c25846518b66137a2a4c549232507f630281fd24e5192e2978d6e8c8310c4215858d261918be25086d2891b01b498843e38d8e00fa163c4a1058d05a60b483e2858f1b1c16340c1818212fa10cc113091a3e4c10c9148891b08bc7c244858c5e123424243f58d7a064c2e843ef808e4e821cec3ef07ea089411890f28447088c1ce8f9b044e45521fac3f5227d18e628686288c6f15642b085d08bcb1794318c6370c824842317c48d1f0d087610e8f8c8c5b099c2ca82608c53142c32b835e8c43186c5cf46178a422afa30ac41f08263e7a309c519158d17ee07b81468bef0ddc93645f58a5e17ec300815705864b6a2f9c1410ef90e161c28387150117c62d984308bcf1cdc2f3436d8d220db22f3c33905851766366830a80a301440b0456d95da13d4566456b8a32146c5ae45398a3614545aa414b8296060a275d31d09d512d625a8abe8a1f126457d44fb808e50b2275c56d15ed12d62908a1c89331484517436786ce0d9451643ad83123832065c37f0cfe032a0a3c539017a) (q (ReplayFast.packedGroup 6 0x27c088c11102a60bac28a836314e9044614b8a6a813f07545f18bf7032a2fca026c3a51d0e1a3c27184c306aa0aa402684570b264d34186409980220cdc29b8677039a05dc197805b01321d942ae8b81013e044409a8061106632643cb814f158a13d432c924109be09c455c414f852e050e28c8a7c826b13b43168cb71b2e3392088c33725f1027e00883370a6e19dc0e6855d01321d9402d8177065e434404f86a91065027e36a8061247213348f6409980220cdc29b8677039a05f404c855d013e2e02079c3370cee4be204cc011066e19dc0bb832f06220184387809909da03cc28c8ba68133434497c8153013103ce5628ab30d0a19c204cc519156901d640085b50861004633b853706f2004409c81cd07360ed429b86770022044438a8379016a05bc09a809900ea03cc6e486510b9e1a342c4938a81e7079410484df1bde3c6c1548c5080eb14dc33b80110272044438a8379016a05bc09e8141026a02640308537039a03cc1e186f9219d004609a8111013214dc0c18011037617ac3b48309070e0874152897300ea08ba008c5370cee0de40e6839b076a14dc33b81cd030619dc29b8379022204d40a7814302ca026411c8e670c5e4c34008414f87361c541528dd505ae50cc1968e010cf63724013814e826b04d40a08628826b04440c18677026a05b41a0862882db14dc33b816c826b14dc1bc82a5286638243cb85eb039a0cb409a41118a6e19dc1bc809902220e6c39242239a562e8427284ed1b2e32f2079cd2b174213b46cb8ab280230e6c00880f31c8607c412482ed1b260bd20f2c6c31001044608885370cee0de404c81cd0eca04e40c1814302ca088c10e88010aaa16d432c81e503e108be40085b5045e194c7cd422f845e3b1c881422f845e1b8489f4223813204445288a5314c229941f08a6282db0de40a1c3451c860d34153816c822314dc33b837902220e7c29b80990e4904d616a842f14a9044615285370cee0de404c81cd0eca04e44178e4b03063804721869302ce050c30783271f8a46d49188235224d02d61528dd5068e04c204cc6770a6e026436f83a5039a04e42f5830906aa0aa405a4099844619dc08881bb026a050409e816f074a14dc1bc83b5092a0264297833104720be426f4495866214dc03083c31b92502c3729314878714dc11c940b27a62ed41e186e504561bfa198ca630a4e1a7209ac1830446044429b867706f20e9402d8495026a05b404c8165066220047338dc882db0d140b68e43227a01d49ff44958446016c29b867706f20e941da86e704730bd45e3823886630e942ab83b4844704441d286770a6e1dac0e68139030639ac02d8223255a01d440085b91035044629b867706f21c5c1528dd5068e04c416b8e011c120cc433d85eb02e2073439c85ed0a0e0442198c5370cee0a946ea83790e2e0d1c0988e4306620cb41528dd50e2e0d1c09894330f2e10bc16a823914a90cc629b876b039a07960a18494816b391c312862302e202d491e81e4847314dc1988497047118a628a8a5a8bdb1d442f686250c4618a2392c76107691b9e73385cf27a615843738c7a868f062c1a3437986f2212a33bc1b1038519a633b86688e1f14dc3b5460d96420c6c59144958c1a14dc0978495064e4872354c7970d511bee2c793d28dcb13b47eb42398dca3e4c11c91948dcb08dc11a8fb28c5b13b414b8a7a8b3b0a6452940dd8e2e0e946428377018e0374729825281bb0ddc12180c7016e15b4133862d01ba00a2074cb711b2e2d2a05bc24901d210dc05b80a681bb03ac06e45578132155c973859c8d8716ec26f4557874a1cdc36186fa81331894364809884e715542ab82728c4f4934313459d82e20262259c29d053229b217cc73705da1b9216ad33d05f212cc16a859c8cd31a1c334817101b51c1690690c509924792381c40523cd1bfe7de8f6b099a3eaa37dc12b1829196632c8db88def0a1414085b1025519a634386770dee19a237cd40b09091ace70f86b306aa3a6a354c6a91f7d1ace3598e1e8de742fc26691da8dd30a6c53946e786aa0aa40b882828dcb336c6d6469d8a322cca334c171171918be7ea88510509173631784da8adb090c1bb89068293126c0a4446782a62e8a216c46704a20714030436d8a4e29f2160c2911625094623381c508ce06ec1288b6906822d92128c47501aa119c12881bb0a6e0b041b68b6f085a17cc3b080f70662125c813920d01c615b21b6c46704a203540dd82c106821a72160c4750a5e0b040e98717066e14dc07b8b6f093605042f984bf06da1b9425e8331092e157c21a84b70b9a3bec6e18e971dfe1bc433446e5893614bc1b682c309b109462338475038a0942310c61d0c4109460dd825106821b8e28c8a488db3147c55f46bb81c62bba2c2c5190a36161234ec51b0a2a2dc42608b6a8cdf146428d8b1884a3146c28a8b1681770de4341872b0bfe17e412880bb09bd119e06a8467037219bc14a851b16ad19be06a8467037219bc14a856a8cdf19bc34dc29501a919be337846687634bac23e87b08517145c54340178d120cec63582a91bfa12941bc8d63002e014c0f38e8703ae0a2ca0593b6813f126c1d8809f2725119e2ee8da281ab03540e281bb1e79027e2978717093617cc13b818503722e04a6080511d1e144c1ec809e81ab035423381b90a36) (ReplayFast.packedGroup 6 0x49c0b68aa880931a6c05d8049033a005a024c049002e1d34158825c8093008c23a80bb0a6e063402480d508ea02ec08880c71629044607780bb002e345454b40498176005c50e819d08ea005c05d85dd045e28ec07780bb02da2a5c0248aa481df044428d851901dd03d614a8a1681df0acc0f38017004603d40778a2c81eb0e9c3a68d7b06fe11b423986b101e90446011822301df008c0d4821d00c2005c07781110a320a74531411181de0d840f3874d02320a5451a81e1040e2a02077c023017604440f380ef0c25044605d811084bb097432e801684bb02ec66741e78046079c1178251853a2982117c0bb1589079e01181e702c108462908a5a83cf06a401181e7044608bc1088016845f08bc12885171479094610e80610bde1fcc40b812f2495091614e8a30845f08bc05d857c845f088c0f380bb045d08e627e8016845f28ec00b84fd056a014466b8a8307622af2111c0bb25a1087602880168413145c57041e78a32005c0118b0b03ce02ec011805100c20c84276851702c22b8c29b89d30ed6469a0f3c0bb00462b1a0cecc3910aa13f42b540f58a6603d2079c0f308f1058e2da830a8297389c0a540e5866a039438841358d762a4a039c6b909bd008e28d802280b70cbc0394023838a06e402d856b00b606c458a801700462d0c063cb530872187412e40238486008c0b1405b818e0a7402d40c78a2e005c063829d164d031e1bf80c70c0a49dc34d410f8e2e0e9405f8c85021e158c2f48601033a00ac93340df826a037a05ac32f016903ce7ee80f281e3156407840bf817e15b20ebc4c504a1070605e824481e70d541db4017802e06ec0798160828718841c740f3838a005e28b80f3002e082455d40f38a2e0a6c00b820914e103be1c081e681d303a454c401781e6005c07740f3802e08242ce40ef841229b200bc0f30536082407781c114fe075c0a18a7b0a3229f413f8061002e492a0a1c2090536070453f80f30632050a0ebc209053619dc5198389002229a433a88310f0e0eac18f8a4a83830a6c33b82091466004453480ef01e6146453e81d714f60e2c7a6806103821fb2079c29b01e608260dc80ee83db483c8e284451fd5058e28b8b5082b7056c15540ef8a3603ba0a9c33502c6060a077c15301dd04d60c5813483cb126c1c641538a36054a077c0ef16710786189867083ab054c14d852103a9054e14e815283ab0a745db415385362c6a0a7c3351a460e7c1ae8028826b144c21b80de81d30e2c57040b7945e286450e838b145502ae861920b0992478a02cca7f052e2992019c7bd24a602aa00bc47d14e5004628a851b0a3200cc0a9801108ea035400b866f0372292200bc05901d204d400b80b6826b0a5458a40e99626005c5c140b7851e2e52019c01101aa00cc05b8519037607b205bc033002203540a9833b085a146428d8b6f026a2da40a08689124a2d8c1d780b7051e15aa05bc755072607545bb403382a6004423a80d50a6e00cc0dd81b9016e053a019c153002203540f0851b0a2a386c0198127052a14e2019c01102a610b401980e882a7054c008847503ca146c0a9801108ea0b0406a41e5837206ec66e41538176054c00880d50a3207940f6c1b914fa0a3c56341e58176054c00880d50b0a15aa0a9c15303ca06e40f081270022035421684c50a3608741478b3702da2cfa0f2c15303c2004421680d503ca0a3c0f6816d158907b60938aa483cb054c008842d03ca05b453d41e5824e29aa0f0c33702a61a3c0a08c7682a7146c00880d50176054c0dc85150a720a3c59e41538176004406a814f8a2a03cc1478abe8177071433340b7802e053a008c0bb0066078400880b70cee054a0f0c29b002302dc33b8011038a06e428d8b14816f02ec01980b681d734442768d08816f02ec0f281b9044602dc0938208816f088c14d81e5037204d40f680bb03ca07140a085370e2a0dec34788291d0e1da41d284c3097e1e5c2c985010a1a127466c82e302e21d2c73183b70c1611e405b928101d60782111c0bb03ca06e40e28223024e15aa111c1ed03ca06e40e2851b043b2d6c5a4816d16ad07b605d81e503720d040f68209853604d20f6c0bb03ca06e40e283410ad5079605d8033002107566cb8b4c82db13b4298416b8bd200ac0ff414f8eae073205dc16b053614dc33b814f02da02ec0ea416b829e14dc33b816d017606ec42a40bb867604e470a85eb03721a0c33685db02d60b7c1a682a90b2a07b40f280bb1c460c320f2c53505f5075628c851518cd05b60a781b90021054e14e8b78829f053c28d85151679053e14d851b0a2a2d540e28a2481df0a64591409f942a071459c829d1635026628c8af8809b371c35c87a901de05c2008c099002219dc0b0871506f6027c09c85eb030238241a68355009901ae035877e813f0a94197809e826b146428d8b40813302640b081bb0c25027e05a8e7e81334f3400886770aba2e040c0830909d20a941a6804d9b1237643bf401180220cdc04c804d0682027c088c515157d027e04c804d013e0d040ea829701e7145453a409f81e60042026c011066e14dc33b81cd013205f40bb832f0622018402686d5026a088c97c809f0222053c6cb846719c9053e28a8cb4826b14dc23f404d866e01842f5832f0cee14dc02692f90dca018409a8ac50a622a9209ac31100c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2111c751021d06ce14980e8834f148410340dd83660142061c0510366030c10e85250331030e0cc81cd01ba005c29380490eea030a06ec1cd03320e6c06e833d06ea043e293804881bb1d6c14640c38522078205fc25f038e13aa053c1c7017e1c5c1d28c850ac6043c06e92a50c46030c0538c490a4a08ba053c0bf0e2e0e946428563021e037495286230186069c2918222814b02941af4077849253540538281250a4a1c03b41eb83d60ac415582c11f550856220821508750b7e339937e845b08b41148237226d08b68d4822d21fd0b3e3b2825f293d031625680c481771d9405d42cd8bfe1382162c0472769050e21585d481c7050c0718bcd0c363062071c0e30c322f4a15ac60305690b0e2f1845c85830ac42018fb6856b0f549af42b183d60aac20c84011f590aae20e841b0e0507ae0f592d3083e10248ee42478972463a091c3a10245090626384c921a907668a8821b02d9058e1978c4281cb51643fa872a808714ac1a78243048e010c16240578eb2015a065c3350482032c2af86bf02c603920e1c1c3053a0a640ec41fd802202ce0fe829d01650a9e2448110851f06d4519428d8092149c0dd819884c7162c34940b18de2082203dd161213a13348bd402ba55e189a013c07b004e0d6c1a4802b0bd2098c058428b86b2002c16d427f810207320ebc0110ed5070e0e1829b03ad09ce31885e50c7a191491d4271884a011c1f3424d8de20932062c413100a4a4c107401589361c542948351018a1a2c28985df05864a3a008c0110029097e00882fe84bb00441944039802200e2126c01110b1092e0088ab084730044243422f80223432111c01116e508760088ade841f004427c4209802213fa103c01115e908160088a4483fb004467041f9802233220f3c011153907860088a7883b3004462641d780222eea0e1c01117e906fe0088b58835300445b041a780222d9a0cec01116d906660088a28832f0044597419580222c120c6c0111a0105860088b0882bf0044569415382a6057c0b0821b214a13248c4418584620894878416da2e644ec10b91ac82c3451c264909282bf467c10d914a82a743ec80890f681fb026c07e8f40828b384439a413ba466446c91c41398496137209bc6c91abd04be00881c719c104463ac854481ff1c6438d803e81e706d42e58307038e03fc079829314b20b3c51840ff81d629340e4829d150503ce1498a5681d71d4c07580ef874a0b12075c3c5297d03a60088a5e81b70f4c5d7871f0975035639b824d0585031e0cc81fd018e1b0420891c8818f10749b040bb8022184407f40b980220b3466f8c9506462fd204cc011151e2c24522839515d50236008808c81130e7c10293ff1ba902060de81bb00a300445618011053a297a024c011160d00ce0088a45160a0654558402387ee020200bca8f0023008c0b0802300a206a400886e3002e026401980111b2e012428c8088809300442ae4017818e004600880170066097c15a80ba80670354008801706fa02640dd82b50092036c01980e90d0204ec657814525d2130c05c9363285a127c12b813702a603ca074c01700220ad498f40db802e00440dd82b50af90126024828c80a3008c02880d58aba08e497140c7809215ba028c02300a206ec00880490a6e005c15a931f08fe02ee28b8a9880a3008c0dd8099018e01440d4823901760822028c2b300922b240288098818f012429b87692952005c302931e81770e2c51d8abb09060762028c23900a1026600b80230bb9004623a80230021022655a84a51541004600885151482145c51e823902c10046044842d0022026405d8d970a2e031c4b08160818f004497181270af22aa205dc099009215bc00880490af2145c572409983ae10b406a80c71b2e145c30d8dbd029a145456d8aad01760262063c0490a2a2bea05dc011009214dc2a9927309a619ec1078fd90e0d022604480bb0a2a058411c8a8a817702ec04484c10a2a058400b84fd15cd02ee0448049002e14540b084fd15f50226145808904120a5432d857c8113199c36e821d00c201242be80518a2e03a457240498e2e01240778011074a321405a80bb0046014412183770a6e031c06d81870a662ef4044833b0cd2320407681a702be1aca06dc0db017614dc01181cc81b7036c02480ef00220e94011824306ee061409c8bbd03f205c4723819681b7031c06d8717009203bc00883a5190a02d401185dd00a203ac68a816081d704bc08885170a76146407541119056497c0c680f2818f008c0e180ef002217d406d871700920e9464280b50046058400880230bba3454097816d018e04420b6c01100461774415925f02da06364bc824482db008c079c29d14a1036e38b804901de00441d28c85016a02ec011805104860ddc29b816d030e14cc5de80f301120cec3348c8101da389c0d340898ed606fc06d8bb5011103ce07780490022090c1bb83a502da061c5de871706de06a464280bb004601442fa818d0c0a09cc2fb817101da03cc5c6416d8176008c29b816d0399063628b851b16a102d61bb832f068e02d415294331baa1b4a0b6c0ef002202ec0ce80ef0022012438b818524d202ec0118d150bba17d428b8b9319a605b46594119a3ee28ea077c023023203bc14e8a4e8233008c05d80ef152d044628b924b1739031e28b931f15c2) (q (ReplayFast.packedGroup 6 0xc419a8a6c8063005c018812794fa06f4293809e806306fc5348017006229ac0de8127013e06be2908a74806329ec0df8a69051e28cc0188a7f293a21bc3c381af0922027a0d7c28f035e28ca018c3a700610a3e53d8017036e06f404f41bf94f6005c19081bd037e29ac35382a105e60a3a0dfc09f14f60c8400b81b51466149c1c58a7d14fe14ac3a787710a8a1a7c2f787f10f0606fc103852514e10e6652580af14250e568d791830446464205dc0b9017508f60c691e681d303a48e7823d1f7d0e4e30891ea83b30764880438f8e2e14cc289438d853a0a4a077c5b10baa17448d9942b032603ba1c4c0e907110d7617490d081d30d7414480e923810e267df811d047b08f48f64387870e470c7cf828923750e1e1c380e9047a476a1c3cfa9040a3ec21c0cac5052a2a42077c02501de31a209bc68f026d0dfe049928e83c33bec0f08f1686fb3e6c8ce825d232107b60dc81ec86f71d6478543798e9e03ba052c0a50a250dd6902920f04e2477a0e1c1c3239e48341588fbe8387070c8e382a31f4d070e05380e91f6902362ad808d00b6070a0cbc527032d06fe0dc82910de9065e0cb8033053a06fa0d8c1b1002d0dae087854306b60dac144828b24510dbe993851086d73ebc8fa81e523d90d8e1a193fa86c312dc898435f86be408a055c0ab0de6132c26390b285b30d8416c84cb099a407a16cc2d91fed0d86810902d09923ff21afd01d09923fe21aecfa7040a3eba1adcfbf1f8209c47d7435986b23f8c1118fe486b309c41698fde86ab3f847f582d31fd10d469329367097d0d2e3a980ee868f1f44413433d8f5a0be20d7c1af002d091e2d186eb048d0cde6a180e685ff1bc42d1824785f250a4171420989561e7494982088473205411c4195832a1fb20f6c1a903d9020e0418247230e13348d242478992091a10ec2ff04390cd60e4801686631e5c6e5432d92e6116a191c74f053d0c7e2c692fa828b0a440a2431587a61c5406f808b0855036e18f80db0627149c09740db81b6005c1898abf064e14a40308abd0a562b242968a3b0eb2186435683151549036e0408a1d0c2e2b1400b852900c2140c19380db065a0a442958ac90d462af430c82c106450cb624492ee81b702a406d832986262afa0a2c18d0289036e00b8abd0a562b2430c852900c22b1435183270a061404194813b064614f43b180db05810ca600b852d147614ac56483970a5201849c388670f5e0c9c28082911cbe04940a08081152e28741b58190864714a42958322864f2aec04086a0864704ec29e92072006482a18fc08114390c4e00b8521037a28720a2c3970d4618640a242ff85fe13dc91a430d8316062412b42d585aa06e45304309a25a444c102910a86070a4423342ff8992131c86f429394a60a4c54142fba40248e410291d884730fdc11c420f87ee083a17cc3f727710bd61fb83ce85db0fdc1e6420987ee0822171c3f707e50b761fb83f081d3105407442d58b8a03a2169c41301d10b0623d80e88563104407442ab881e03a2151c41b01d10a4627780e8851b139c074428b881603a2144c40901d109c620380e884bb1014074424b880603a2120c40101d108f61ff80e884470ff4074420587f603a20fec3f901d1079620f80e883c3107407441d3883203a20dcc5c101d106b61118204834f069c0f040158e9e0052058c41f016103c62b380f0825f04bc563419d86960a2a0bfc58d04e104de1518198826b14bc09b403180620662079c7df033101ce07f844e809b04d45244037833a013435b81d300e6368c01b85710926043201bc04d00e61adc35a8753006e14bc35c928f02fe31a40d64073809a03cc02687530d721c440bb8072835b511c385419d838e0132053c40d01d1013600b80a70372079402640a783a607f2026c51f0a4e067201bc33b035a074c01b804d011900de0d6801703a606b4053828906860d3401b86b90e2216c466d85d0835b1ae43a981ad05a603cc35a85b10d6e1f8a0d6c6b90ea606b41a683430d6a08f419d8710847b03cc2d885d10d0e1af2117d29b082e1c8a111c241218e1334913421da3fa47ac85d84df09960182103c48b0912005a102d0b723ce132c8f941f994960a6c52941eb837202020f3d43d28b6117426e843507c507868d5863d232906ee33c8b5e8367050c063c0c7086603a20d4c48101d1069e322863b232d06660088016814f00443b3808d014e070a0c6c3eb01d1043e21881eb01d1014616a80e8802f005c02840e982be03a408781f882bf072401940e9853a29540e3815f002206340dc852701d106561cb925f10c63a2c3989295029a1a7c2c1806082c30e7c0018c850169043e0e481c7157103a60d481c7143d037656380c38a4e287204cc3a5294501263fa8597088612dc21a83e4806706ec01940178376005a019c1c5002f06642938199002e00cc0248829034d00ce087824b006603a406e8205018606540cc81e706d6058404c804882c3149c0cc409985ba058412e8099073608f2087c0e9002e066429381b3009100ce030801701ba030c0cc81e103ce087401982071052043a10ec0e9002e156a0f0c0610332043c061819501ba081418b824b01d2005c0d9c3750731005e00b80e981ba073200bc1990446066406181b3002e1d84290820701d2090c36883030a4a0872074c1e10532) (ReplayFast.packedGroup 6 0x57c06387630c9607ac1c181c701be1cec01384b081bf02646d140dd82be08d40d880c70ec61c5c32585e103d60e0c0e380df0c720e946d140d182be08d41ac81b1018e1d8c0248333036a071c0f5827701e205240688019002a0a6c06e40198032159409a814681a30ccc1ac80490292057c11a81b1018e1d8c27980d10bce137a068c33306b201240a482770052057c11a81b1018e1d8c38b80df0a12071c0f580d108b6516469c8257170a043a06fc359046a029406f4149827a32041708609086a0cc206fc235041502960c59274809308d41ac81b1018e0ccc0af81c70b221c7c3b1871700924e8c308937b0d2609dc1bb84a1064605bc0b282db03d2051c01487db03de0292024c15f046a0d640d880c70e3e1d8c38b859109364a3c364935904ee17cc0a480df0baa12340244359838e06bc0f581c702be0d643504361835e11dc55e4359838e07ac9e581c706ab14940d7434b81ce05d40874135826a03da19bc1c70489031e11a811102be071c0f580c6866b060408743338302043c0bb823503621c242c48654864708d496b40c781ba0a74063426f835e1994191847704dd0c8e5458521142d035e06b809d24a90c261848323240e09c48f0432383a6092c8f44309a44a47bc1209210860f162c0c9870c85e70aac8e191bd04964722155c2ab23b6088c90142ab83fa0aac8f340a3845208dc1844033814600ca056c0ad006506560ca8032806300c401942d786e200ca167c379006503be0778032859b0dec01942cb9ad600ca163c3370065039e0738032858b0c8c01942c3869600ca15ac3c700650a9e6a1803280af015c01942a18ae200ca14fc2a700650a6615a80328087010c0194111822200ca075c0eb00650a5e3528032823b0474019428f860e00ca13fc46900650096012803284e71534019417982f200ca110c221006508361068032821b0434019425f8f1600ca11cc84f006508d62948032838f071c01941f98a5600ca0f6c74f006507662968032836b06d401941d78eb200ca0e2c753006506c62a280328353150c01941a18a8200ca0ccc53f0065026604c8032820b16e408282c3007d065e23185a7017106162d8859f249a18aa015c5b1005502be0d7801507320a5c0578a1c82fb4ad46be416d835206ba028c42f00a1058e0a98231042e426207ac36b006502fe1e88032816742b42649190806700cc05940bb8e1200760d08235003902ce05981eb032d02ce0cc80b2817308e416e40a38146026c95140ad8946039a046c29b002900e629380f51439005e0ec818502d900469be80bb0022005c1e581d6802f00442a180ba8023005c0e3937d002e17540e28003015a004424d808d097e05f401c80b9235d00469be8039002e00449be8003015a48fc046825e802f02fc1478016817f02ec05682c726fa059c00b81b10542137c36784930baa07340b180be839b48dc8ff8271247d06c605d816703620dac1c481c3858a2e920d8c0bb02ce0dac26f83890b1a174a0b1c2cd0e4502ee0b1817926fa057c00181b102c64bb40f581cd002207b40e18181011a02ea0e1c1ed26fa058c976815f015a059c0fc81c3058a2e941f39459250a09ca0fcc1b103d60734008832f059e097c91082a31f8d07b6056849b03da05f425f41ed893602b4a20937d02c6057c0b38183028202e41be41d783ae005a0b1d37d02c6175408741e1854609040538f9c839312bc95441bda31205fc8be416382c600cc0b180c926fa06643b241638302059c26f86cf019202b4163937d036a071c0e4816300de212404a80410ec616840cec015053207e20b1d271060a1d8c39583bf255e0a146d140c794c6149c50940ad82ce09fc294931101590126063804901cb03940b18eff03ca354a0b1c2a303a6356a072c1e11aad02b60b384df033a09fc16b86cf28de1b1c390871f0a8606f414f937d02ce039c087850902f603940b184590d3216640f680d3015907b613282df05962efc0f681ae85bf007c0d742d7833a09fc0e4937d0c2215a43b142cb86b20d541208fe681cb011c072429f838e09fe0ce937d002e004414f86110ad209fa14fc01106d209fe0e28764833b06740d8829f066609fc14f8181065e06749be801105be00e49148fc1054b0a248fa429f833a4df414f801700221844001808c853f06749be801702ce4c4428284df0d8e0714046801126ae3afc05c8394833b059c2949311033a4df40b3829f065e521ca67937f09be110c028429f833a4df40b3818328f6014414f85d709bd0a7e2c584df0d8e08bc165419d833a059c29484db0a12137c36786c71ad606f40e3937d054a0b3414f822f0b2e30ec22f42a5838e14a42498544833b059c6b5937d0c22059c26f86c7038e19fc294854526fa124c0ce82cd253906760b3852909b6143428484df0d8e0cbc0bd819d1ad6071c0de82a5253e0d84892859106ee30ec69a42a1865e071c0bd82d705c20d0c424858082c70cbc152828f0cfe14a42b4816702c60b5ca198e01038e21246da830b26aa0d3c36387f7007e03e42df428f8a52059c98841af835e0cd455d41af853a295a093d0bd09964802018d43d01cd005600b81bd013e06bc53d803100c20cd45368017037a027c00a8a7f024e0d045348f4d0fda218c3034127824e005a0dfc36d013d005600b801506d906560ca8f4c8063))) (q (ReplayFast.packedGroup 6 0x95c04b803d216a0ba48c3403d83a201a42d782e3100e0d7482b90a3007a04541a94005803e06a4002800922dd011600f81a9000a00248b7801f035200240ba90d103a2007c0d48019001205ec0ba8181036a071c262806500aa00448398115008a05643d587cf00be2aac93880c901c228e2064d01921f240a202fc3f509bd015603281d1003e00640048175030205ec2628427015a095c04b804520ae418483585af05c64ebc87c4045807a05ca00fc005003200240ba818102f606d40e384c5001e011403b80c9240a458c83490bf00aa017c2bf80651c7e007c08e40c980ee01140078005003200240ba817b098a034c06b80c920de432c91580650afe10fc08e40c982ea002400780c9098a071c0f5817b02ea002400c8005001e011403b80d301ae019407e84f10c6a41b491884df023a15cc5c240fd80ca16a40e8843d003e10fc07e8f4120da40ac04b803d022a09d41a987c90405047601e811527e60bb2069c045001e001400480d301af45ac31a916c81a7011400481750302034c8d182e92195034e0c081750012003c06482e90c6a4682064c635219101de00c800902ea137c1fa82aa80bf458c9039069217e015481180650b52045413a907d02b101160ba8235008a16c426f82c700be1cdc37e85cc808b01dc0ba800f000a00240c081c701920114185919b00aa2aca064c23503621cdc943805f268d031611a8d4680ef001400481750302077400781c7008a152402a8a50808b19143219222800b05d40a88005008a017e00880c926fa3f54214404580de00149cb827904f616e47e5817b02ea05440b4801104ae0c34048800929ae06040f581c70352109c06482071e8a039c94392af250a01dc285861f047e08bc06b84eb246d00160bd817502a205a40088257012e0c34173801900120604262800520de468c86584df23d216ec0338044800b05d40a8817b02d2004412b830d05ce01bc00c800929ae06040f5815f038e131426f80e726fa362c2dd830105fa142ca6a805f000a461c82b80670b4e02be08a809da71a0b8a02fc249013600cc7e680af292e0954275861121990016124809700de001402f8067203e026c0198fe5015e525c12a84eb07250016173804520c2169c171880710164a641728159000a027482485871cf6147417a409d867e10a40d49072808b00f408a81590f4e0b94961835310160ecc2a881cf05c6444402291ea803300240ba818102f613148bf90af20be045404e80c502a200448de801900ce47340ac85a705ca202c17140c582ea00240c0917f013a05ec82f90af022a13148ab806502b21eac3e790af26de46f204ed0af05ce0ba40a891568033006404e800f008205d40f581c709be039c163896b0e6e034c04a84290dfa3f5200cc009038e00648e1809d8012047203fc22501090066238800f08c20b7a004c17502f6131403f8091003210a40d4809d026204d425680c5007a083c410929925860bd42b98587001242dc889813d27f1002601e84ad041e208494c82f50b0e15cc2a3881f260a4b0c06282e30012019c9f59087027b0acc0f94135a0ee131437882f9101a20f48338237108d04c603f8019085206a48e8809d00fe006421481a9098a1bc417c881f260a47040ba84c50b460b8c03390b0813b01fc00c8429035206040bd84c5235e41740629182803305d403f84df02be071c11a842703621bf432a801901921d8c366819c803301fc048842702be05d426f80e7046a06c437e80190f3602b412b8509001e1164250817b29ae07ac0e38151268e365439d813101fa02746c4826e8263057c0e38265033901fe0ba84df07ea04c40d4804980fe074c024407f80fe090405391be80ff01fc8e24131846a06c406ac0d501ba03c616991f481cb45fc138917c807300e41f6812e81bf0af43bd40dd8446081491440d5a3820474063c27123a1030611a849b02f205ec0ed80270c92030203fc20523b90126179827105a646ea00cc0c70032163473381810285006602480d51b2a003c06a823509b20a9c3b184df02ca05d40bb81b5038e012413b802703d600649c58721059201fc1368029036602f40fa401989be053400a829b1476006456240d5818e09dc013800f046a0434a0384df09b205dc0ba816509421a4c17085d5046a1364215948f258a50f4068c0bd0f2d031e0248027027a003c0f58235038e05ec0b780e7058e137c284850d094216cc9a385cd0baa10ac2c680d500e60fa4098897d273a50f2024c01102ce01240bd842b0b1a1952024c67f065e399c2e74027804e05e424d800f24ca12f42cb804907b2031c10682cb0b66059c27980d51e35031e24d834a8093126c2ea834a804f05bc165400f846a031c1ac8049001e126c71584bb24ca000c2ea81ff02f6039200cc01500322bc45558abd0772288a00cc69105362b22007c359001e1814063815f0031003e0af8359001e180c0638019838e0672007c35902be08d40d880c70ec6003c2f3802700320334a0284df08b605d41eb831f021d00661ac82350362179c38b81b5038e501426c84df075a128400c84f2804f0d640af82350362031c3b1800f0bce06d40e3809901ee0704a02802709e6137a013c00f06b203340af82350362031c3b185e71c9e0d3c1a1845b00a60982007c0d106b2182494584350bc2037411a81b1001e) (q (ReplayFast.packedGroup 6 0x12602482f28073007c0ba80450362097c0fc802b007216cca1f403983620764035804119d6057c0f58181061606c411a806103b20a140268da3054200e2022c01f000a011413985d4809b02ac1608381147e0c0c5554045803e010403081b519d600ac03582850baa05d40eb86fd01560b640f5804d0582149c511403d821207ac61d401f870e07841c3801f1f4207f47d5403b85822962018c06d068a025200fc38704ba0ac48de401981d6175200bc017233e08148c0401784460392004c23509e6135c0524007a31245f41699186800305ec0ba80050596137c07380ad0a1614342508009002e0004003842304ae003c00c801f2222456c2d6906102a2362c180803b05ce4df412480711fa247aa00fc00502ea0b2c0038423015a095c00780190002005c00480e709421434285817f09be06040bd84c5003e05446c5830105ce4df41248fd105c200c4889904522321bc40e44031807a418c8f882b9006100f637883bd0462419415d8be0803f457482790e70de24bdc95d82f880331e5ca4780bd21d1001e0008017001200140ba82cb02fe011c0bd801128c21fd40a890e722be42548ad915d209e08c41274001802e00240028175038e0b2c0bf8047030205ec2628001003e001ca3087f505c2006413890ed22e60ae42578a9a803345a487582b90462293a003c4c502f605d400282cb02fe002400b8001003e001c07384a1015a137c0f5815f0846095c00782c7012e00648b591690c7e458a00cc03d22ca426400c85470a9e169c8b8934724861b748b982f9057a12bc0cf4019822a019c00c87c7100e202c95982f9041e0c6c18e89290c1a04a41a9403d8de2168c17c881f260a0b8c03390970c7e426a00fd051206a414c03382ff04e1001e0008175000a039c25082cb015a137c0c0817b02be00440ee83050bb21b3c2118257001e0b1c00394331ff61cac3b140078b361e5ca4780bd03cd000600b8175038e001407384a10a1a142c26f82cb02fe02b4023818102f61314080806f02a2362c1808095226600a4173937d0492003c04b8fd105c2007c00386f10b460be440f930505c60004033803d077a044c31f9088807b40cc038903c800f1314003907520961bbc15d8a9e800f001c843913b00ce0454377833c800f0ae400390d300631bbc2578caa803f007c863906b225a001e0338115000d007e00f904920e208c415d8086803f168c00c9085219a00ec038401980ce02ba00bc009000a05d4165817f030205ec26280170032452c82b90a3230e467c0a8811500ce168c173809c803305d400280ad002e095c04b800901ce1434165817f09be0f040c0817b098a00640de914d20b242940808151022a019c87e82e7000f4f940e7803b000d00660ba8005015a005c12b800901ce1284286850b09be0b2c0c0817b0032451c82a810102a2362c18090f726fa09247e882e1231a1bac25782bf195500660ba81c7000a005c211800f015a095c00482cb030205ec0af84c50b4600640a882e726fa007c1f78031233242a482d87c700ce33b2018c24700ce428431f90a6803f108c00f40198846452431f914e802f00240028175059605fc0c0801102a2452c8a38271229900260ba8005059605fc0c080090032005c018824104e20a5c8d74031802e00642d78069001207440ba81c7000a0b2c0bf80ad030205ec0af84c50846095c171800f100e202c959820f007a00c4852403d898a16bc03482e310164acc17c842302fe091c01e83ef236218fc904403d8dba007e00f90e88063025c0bf9059022a12bc1a991ad00760fbc01880d121f9005e00c85af00d200240ba81c7000a02b40af84c5002e108c12b82e3001e202c40792b30fa20be436e86ef0de24dbc21182cb02fe434c01e83ee802f0064004800502ea071c165817f008e06040bd801104e251843fa82e1002e40ec84390d30572085c17b401785c207dc1748db1042e005c32b904a803300240028175038e0b2c0bf8047030205ec00c8045002251843fa82e100aa0194831911323e2085c127406585d208945284055a06e42dc84090bb044a0caa022c019001200140ba82cb02fe02b40bd84c50846095c0078045216e42e437885a5044a15d40be82f8808b025c21181d1059605fc262806505d20114831811527ca0cf43d386ef06a647c401d83ef0062034488940458de243e41a382f8803300240ba80050596011c1e0818102f6415484f81bd0032108c00791850c7e462a01ec031003f02f40ce4019a8c21fd487b918d0436093a004c1c7000a05d40c0817b0012461c0238235098a006404a848d02fe1fd485a906123ce4dcc8f540198b5a42d40479060801300140238175030205ec165817f0012428c86382250032108c00790bf0c7e432200cd0c721460b2c0af801128c21fd4125811705c242fc1dd81a90e2500260028175059605fc2d7806903ee05ec0e384c500120ba400c82e30022518400f808500fe085c896401f8cbe294200cc2e903ee202c40782e50fa20564a0981150cbd00260028175059605fc0c0919f0012108c00791930c7e4682004c17f233e092c8c981a9234d00160ba81810012006400f81a9008a001401e805504464344174805f233d01560ba8009008a001402a82e9216901560c08009230d00f60028045003e06a400c800902ea06040bd84c5015a) (ReplayFast.packedGroup 6 0x1bac02781df2121013e01990d700f201440aa90e1217a43442cd806b10be08ec027406b8066435c00f90c500f2014411c84a90b36434441d92b30162013e02790ac80cb434401990d700c709c485e4033803e43140e38033084e124a026d0bd038e0132019c01f218a071c2498f6d217a071c01990e1289a013687184df00960182019c01f218a42f402e8421216243440d282090456087c36e90910df6427200fc087003e42f412090d0803f10f4238804521a20ad40fc81d9003e435c0198f6d217a168c0268fff0206498c03084c721c6018c23190dd00ca01ac87440658b6e4aba031ca3f248e2bc2026c063009900ce00f847100f2043a00fc01f21620f4c21e817f1eda42f402e8033032e4372019c2b503f24fbc32190da803f01b40e38033078211c400f4033810e10f403283c108e20ad412f90bd0a0607e40ec845b27de00cc4b990dd1ffe424423185a700c639ec9d882dc80db029c86840658c8a435a026c4650171012e26684c721a1011611a82b48083071c6d14031888e00ae32785970a2612dc006401d80560074138828b1aad00ae78b8d5b05123b8a00ecedf03ca353a005c04903520112003c1c7000e002c10381b5003a10a400f81090b1e152c1868033067e023c9868284803b002c0f583d302be071c14e84b48017001c00581c7003a49ac0158ec30f2e06d496580f7016a03d4a308ec3036a05040e3926b0baa0364247806d030500ae06b801e803b001c0e3802b003a007c024808f109203bc142401d805606d400381c702be166c76194610f2e15e4018801d04e6175401380f500c206044248175261201040b88737009901060e380fc803b3b0c3cb837728c2071c0af8763055a00b41a6810f003a0e32018d4611d861e5c00581c702be06c40bc81f908aa01842ea80af0daa016c1c6402b800e002c0e3802b0b36014c76194610f2e114c223845102820ddc0d48199009600c40838041030221240ba80650d2e12dca394041808203d2032c1c7000221241ed85d50b7900c60da81c701de03e407a816100020604424803100c24964041807b044a06b2025c04304cd010607785d500e20ce400b86148057001c047804101ae071c015404581aa0222020c0ef0352022407781a901a900ae4248284803b163c9f686f6800f071c003801d030200ac03785b5202601042ea85d1287e0c1c0d480448083071c00e80070056078c0da806f202600cc04882070b6a28841cf817b012a090c2b281c1028e0a1c4b580a08057007400381c702be0e3404a82430082081c1868425036a00cc1428363050200ac1a68252806700cc9314041838e03bc1428283074649c200ec041003a0ad40e3815f053a036a00ec041000e007400f858d038e057c5c2804b0c824f4c1c680950132084c30287628097001c00e801f0b1a2e1402083d7017e0a3c2e4854b0e12012c047812b00ca4fbc082827d04f602540f5893b017a053c0a58074812b071c0af84b2811f071c0784065838e0ce41b7801f0b1a03fc5c2812b28ba003c0d080d1094e008400d814f10a1012e05d80068083001c00e801f0b1a17542e885b500ca1c240478218803b001c00e820701ad0076103858d0ba216d400e82070b1a17442da8100800f001c020810f08a60142020c175038e00040308181000e0104051806f012a081c21484570096190c11640a382a6045c0514007838e044c000818100c2001c063817502a6045e118822521d641ec87340c7822606040e3800100c2031c0898181038e000403081750147028c0b1821722d213248ae40a3a25a444c2649086800f001c103842907aa044c0c081050096069c1149438800f044c0c0811700de025402380a3000d045e08981810d5d044e087820701e901f601f856500f9042621a832d2499041e01f833903e104060fd821481fb0a14078c15f071902560e38094803f10ac00f40dd8282025c95685bb030600fc19d832f1cc5021e0e380868013037409f82350011039e37e85d481cb049c8f640e3884e16cc01285d081c3156473b40dd846a535c1ef800980124a3a06cc33b0ba9035e0d480e8808b1184022825e81a717540ba864081a307fc1f440c9836a28ea063c17502a5022604491ec818302248f680f12381022606e8088815f043c0ba81ad0156092c056c1d323d9027604b80d8811f121412082a31f223e0c10b8f748113031c8e7408782be0d840d78477007b0a7452c402d82be00b401e81eb038e0b04511808705420c3a043c6e9157900f60ba8001038e0184055803d0b6616dc03f863b061101fe03f9202807b071c03080ab04e605ec0478087012e00f2043c04702fe021c1f3403d805a09cc0e3806101561b6c0bd8181011e06d402383dd06ae056c01f806b007a0ce40a3808901f1023e01681b5038e01840558273008e516422b8593255e023c04b86db007e02740ad85e106be510c014806f106a17443308309050a038a04ec1b5038e49c204bc49d0c9a12fa047c3390aca063c7a8402d838e011c01684fb154e0f941668273018201840ba816d010f4a14042c375061218cc278807fa3ba13248604071846a0dfa036d13d06a101a62d885890d560064957406786ca0baa032c065241a3efc12e91ec80cb0194151828923c901967d782411f6900960c985d4802f041c0124007802e001a02ac2951499)))) (q (q (ReplayFast.packedGroup 6 0x71c01e400f838e07ac004829d1426071c00481eb00c6003c008829d009900460e380090056004414d80450c0a0052008c1c7001200ac751886f0f0e21ac42186190582004452381b90c8e17a474385c6802300ac02381c7001200ac0088a9f053615e402a4011838e05140308341002228641dc8a94808f071c0048195038e0942022c01f040e0f4c4b58315026612f2001c01f056a000a015c01f00ae0b34340829f008e075c08883490bf200d40028449009e16cc039400f80c6003c0f5802b03aa0022015c1eb038e19940e380091d4621bc3c3802b144a286428f8f4d145a0a84515402b838e0a74108400f83d6071c0da8009048a00ac031805b06ee017c00781c70a422b9a007c1c700120d9414a80011d4618643488ad110ce053418887af008a060c0d48125001e0644054852124ee2a2a02fc1c72796002202dc009053601560e3801503d603cc0df402b838e02040e381b5001209140e3806300be06d4004802b053a296a015c1c700c2019402a8521005501566cb8521038e002450d80550536001c04f871900b5019600f81c700120ea429080b7053e147c5164063838e072c004405f838e017c57d81c701021262011c0230011017e0e3805f00c21864160818d0012204c751405f838e2b9c040866280bb0a545444059838e03ea004c1c702be07ac50e8617038e01740af80650012017c3b183d303760162004c1c702be01740328ac90012018456281b51476051455e405f803e071c0af806515920024030805d158a1a8c15a8291157a186409d405d803e071c0af80651592017c15a805d1579017e0af81d7025e071c0af80628013071c004815f00ca2b240da8a3b157a186402f805880cb071c004815f00ce4bb40f6806480cf071c00f800902be294c00383250d8a0b3c0978abd0442038456285c300c2019c103842907a61b62033c2910479017e00f84a10d8e04e202ac1c7142500260af81c70192071c55280551592017c103806706521c5c00482ca80cf071c55e80610102063450e806b00ce2afa035c28d09a1019e0e38527025e0c6409b8ac5062e2a5a02fc1c703d6287402a8ac9021a0c4a02ac01f038e057c02a805f053e019202fc05502be071c55e805f03ae0196097806383d6030a02fc1c700bb06d451d8003029a1a4202ac1b5038e057c55e8aa507221864399886d0f6e28ec08c8e8b00c205340f5804500aa12d202cc00714a501560d48026808b01140014053831a1352015c1c70055008e1d48022809f075c17840498852012200bc1c5002d012e0c3838e808f075c789401f82be071c00f81d9066e036a00fc023038e036c0e3801f035e1494025401f838e013c00f81f900960d9411a80610a0a014c02a8b0d036e2adc02d8aa30bde0c843f780670f5e011a02ac1c703f23d242938b0e80a7071c04081f9003e071c287404f838e007c0fc80588097071c04081f9145e007e0e3808101b64f2c1cb804b0eee21b43db819b003e06840e3814d046a01840cc87050c7a48cc26491fa803f071c06d804b072e1ddc43687b70336007c11a814d053a07e488d925906e60684065804d8a4e298a00fc1c7029a08d400f80608097071c06d829d072e012c3db886d27222962025c1c7046a018434f83970336053400fc1a1003d011e0a680470342000a023c2070791007e00f80e50992012c91c4039812e1b5a01ac0050e2500ce0e384eb043900ae3358a10800b001419a802b005f06a4016c175000500ae00280f48047071c1c680550525001638481770007000c060802b038e000c011800500c2038c00182fb00960392015c0030092071c001802300ee0184382816d007237cc0d84003838e008c00f800302f600b40008061036207e4382802f0056039404e817e805f132412585d5245100ae8f280ad23e9000e011804702f60604001913300de00ac1ce87950c6e001a015c239257e166c7618007055219f496c4003804600040308199030205ec001801f0926111c229802f0472212425480331e5247b483991a71fde45bc0158115006a1fec91b87c9057a09aa019c003003e0a4426480b31dee419c8b0802b01be47fa017c0230002124c2238061033206040bd80470006007c026817f19d612a401984c9005e3bdc01591fe8067000c7948033005648da026c003009a3ca48f69229226a41cc8d3802b031a0ae40e6871305c21bb4653404d8006132477b911d20ce00ac12781cc806744d40969072805f007c1468291099202cc8b087812239008e011802f1f7e48a414591ec805f008c1ad81e50549008e01180e9038e00cc01780610096024c91c4033804603a40e3801f09920184017c5d509be0b2c38081c28047071c02f80610126039200fd0bd003e43140118207005e3db414490d0805f00bc86b801f218a038c026402fa1a2007c8628023040e018a011c02f207e008c7b6803321ae434400f90c500ca108c858824d030242b2017c02302f63db2011d0d10066435c00f90c500f2014485e804f207e00bc0268023212208e42cd80530596017487085770dd64bc411381f301ba427202ec03300f2013c028802321220b440c140238066435c03c804f009a1a7c0c18311207e00bc85e805d0b464344032857b0466077c01186eb0f120adc8709305213a0b8c2629370809f00cc86b8079217a0144868815521c2) (q (ReplayFast.packedGroup 5 0x1c07385d5004a088401b80eb00c2071c00483850026000c0a68021036a0162010c1c70012066c3d9881900a60172003c0070037004c00ac02f01e9001e00f81c70026003c13981b10baa1cdc19c804907ba048c2f38061021e05d400a8561000e071c007827305aa00ec03f40158baa043c0bd80388027007c0078207051e0ad400983d3002a006c010873b085236a41008b5f0dad008600983d3040e008425d846b093e00a2010c01f001e008496d82c503d600f2010c20700260f4c015800f085206140b8849d1cbe05ec05f401b803e0f4c15a828f040e0b1400d87370042008c013802b8b1610a2013c01f0d2a05c4197846e80471584966842880430f4c10382d72846180c177401b803e0e841e9820706721d2c0d581230d9610a42b2858b05ad0056009800f051e081c0134013838e0054009800f036a07ac96594930089004e00f81c7002a006c009818900420ad4007828f040e0b1438b87370e7e008c015804d00c2011c055804b02360484322803304c606b2019c03306ee09640d1404b803e071c00a800f0e2e081c15a802b009a0b14147873f031211340248da9030a321496684eb0095011e00f8189040e011a026c01f075a0574062404b803e071c00782b50e6e062414782070e2e018410e8047823e113406980488057007c0e3800f0e2e0b141478015056a1cdc39f8023040e0a64349807d1b5210a4087802b287a1364030804709d605d410e404782ea486a015c01f038e062400782c50e2e112c0ff83ad0236047c0908061043a096c9e884ea80474f3c1578c850c210056004800f058a0a3c1038015004606d4015846105324c0c2f482ef279e055c0f58010805700541038029817a133a011c01f001e1c5c01180a5002a081c2674023802a081c284896b08b6180c06680cf017a00a200ac01f038e0ad400783d507ae07ac00a802b008e4b6c5c680230bf500ae00f801503d60f5c1ea800f0e2e0294014c0230051005600f800f002a1c5c0b583d5001e012c0f580150bd20f5c00482c5051e14340ab802b01da0042025c01f038e003c15a8737002a112c9e7859f18c200ac3e280f709be129c02540478bce52ba00ac3d707aa081c00a804703d6008a023c029028e026c8744023801e011c04c8022808f007c007808b0672048c15a82070e7617c402282431829011600782c5007b00240e3829507da149c50b4015805606d400a402b801e0a3c10381c104ae190200ac1c7040e00543bf92b108b90056007828f040e022c3204011838e0044516852115f100460e384eb00221c7443087870a4e071c5088a2b0bde2862008c1c706cd003e0da8009001e) (ReplayFast.packedGroup 3 0xc009800f0e2e00041398037038a0014021801700360c1c00380eb002216c49e7803f086a03a400f946126a2003499082688037007c0058035003a00c200bc001001e004c0e2802c80230ce400b4007838a001418385fd00d2005a000c0130baa004c07a81eb003e071c0078013000600840da810b0b5651840038009058a006c0ba81b1000205ec03082e109d6004410e8737061218d404240218026002a003c0130baa00542ea83348007004c00385d5000e004c001800f01de09fa003c0030026003c00381c5000a1c42003c0130006083407a81c700c200540ba80ab035a0b040dc8aec8007071c34f8013001e))) (q (ReplayFast.packedGroup 2 0x17540284007800e007c0d881c70012000400781c50119001e00383dd002a071c0048001075200340074007838e000400780090752001c001817f021602340e280348007071c00581810baa07141838002800f00241d4800f000203d4003804105861752006c0191b45001e0e385d50326000e0758da28003) (q (ReplayFast.packedGroup 1 0x4f2a001c1c706aa00060e380090002003c001828f0119000e000800f00120ea40038003038a00140058041060e03aa001c0090752003c00080070006) (ReplayFast.packedGroup 0 0x38e057c0018001064d000e0f58003038e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38193 : (runProg 6 (evenMask 217) (s38193,get4 s38193 0) p38193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h56 h64 h76 h80 h84 h99 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z7082,(R u1 Z3 1)⟩,⟨Z960,Z4684,(R (R Z7796 u64 64) u99 99),Z960⟩,⟨Z1823,(R Z5377 u84 84),Z1823,Z1823⟩,⟨Z2778,Z6218,Z2778,Z2778⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z3986 u8 8) u84 84),(R Z7311 u99 99),(R Z165 u12 12)⟩,⟨(R Z1195 u88 88),(R Z4814 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 Z2042 56),(R Z5560 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2984,Z6436,Z2984,Z2984⟩⟩,⟨⟨Z383,Z4187,Z7519,Z383⟩,⟨Z1404,(R Z4892 u8 8),Z1404,Z1404⟩,⟨(R u109 Z2318 109),Z5781,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3087,Z6608,Z3087,Z3087⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4396,Z7691,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1536 93),Z5213,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2529 49),Z6050,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,Z6807,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R Z7143 u99 99),(R u65 Z28 65)⟩,⟨(R u24 Z996 24),(R Z4759 u8 8),(R Z7816 u64 64),(R u24 Z996 24)⟩,⟨Z1856,(R Z5402 u84 84),Z1856,Z1856⟩,⟨Z2807,(R Z6268 u108 108),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z232 65),(R Z4015 u8 8),Z7345,(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),(R Z4836 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5615,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3000,Z6512,Z3000,Z3000⟩⟩,⟨⟨(R u65 Z452 65),(R Z4261 u84 84),Z7540,(R u65 Z452 65)⟩,⟨Z1426,(R Z5076 u84 84),Z1426,Z1426⟩,⟨(R u46 (R u45 Z2336 45) 46),Z5844,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3197,(R Z6640 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z758 80),Z4535,(R Z7713 u108 108),(R u80 Z758 80)⟩,⟨(R u93 Z1592 93),Z5292,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),Z6088,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3413,(R Z6841 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z7204,(R u65 Z62 65)⟩,⟨(R u29 Z1051 29),(R Z4777 u8 8),Z7844,(R u29 Z1051 29)⟩,⟨Z1937,Z5436,Z1937,Z1937⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6364,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z286,(R Z4048 u8 8),Z7371,Z286⟩,⟨Z1330,(R Z4853 u8 8),Z1330,Z1330⟩,⟨(R Z2187 u110 110),Z5708,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3035,(R Z6544 u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z501 76),(R Z4292 u84 84),Z7559,(R u76 Z501 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5100,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u80 Z2471 80),Z5976,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3254,Z6674,Z3254,Z3254⟩⟩,⟨⟨(R u80 Z818 80),Z4584,(R (R Z7740 u64 64) u99 99),(R u80 Z818 80)⟩,⟨Z1712,(R Z5326 u84 84),Z1712,Z1712⟩,⟨(R u56 Z2645 56),(R Z6136 u99 99),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3493,(R Z6873 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R (R Z7258 u99 99) u108 108),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),(R (R Z4796 u8 8) u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1976 u110 110),Z5478,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2953,(R Z6400 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z315,Z4152,(R Z7396 u64 64),Z315⟩,⟨Z1357,(R Z4873 u8 8),Z1357,Z1357⟩,⟨(R (R Z2240 u99 99) u108 108),Z5745,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3055,(R (R Z6576 u99 99) u108 108),Z3055,Z3055⟩⟩,⟨⟨(R u76 Z545 76),(R Z4338 u103 103),(R (R Z7604 u64 64) u99 99),(R u76 Z545 76)⟩,⟨(R u29 Z1501 29),Z5152,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3311 u120 120),(R Z6706 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z905,(R Z4643 u103 103),(R Z7772 u99 99),Z905⟩,⟨Z1759,(R Z5349 u84 84),Z1759,Z1759⟩,⟨(R u113 Z2714 113),Z6180,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3582,Z6993,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,Z7087,(R u1 Z9 1)⟩,⟨Z981,Z4703,(R Z7800 u108 108),Z981⟩,⟨Z1827,(R (R Z5382 u84 84) u103 103),Z1827,Z1827⟩,⟨(R Z2782 u120 120),(R Z6230 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z174,(R Z3991 u8 8),Z7315,Z174⟩,⟨(R Z1199 u88 88),(R (R Z4818 u8 8) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2067,Z5572,Z2067,Z2067⟩,⟨Z2988,Z6444,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z390 80),Z4196,(R Z7524 u108 108),(R u80 Z390 80)⟩,⟨Z1409,(R Z4897 u8 8),Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z5805,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3096,Z6616,Z3096,Z3096⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4451,(R Z7699 u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z5230,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2549 113),Z6062,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,Z6812,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7152 u108 108),(R u65 Z34 65)⟩,⟨(R u24 Z1000 24),(R Z4763 u8 8),(R (R Z7822 u64 64) u108 108),(R u24 Z1000 24)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5410 u84 84),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2835 u120 120),Z6276,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z247,(R Z4023 u8 8),Z7350,Z247⟩,⟨(R u93 Z1287 93),(R Z4840 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨Z3012,Z6520,Z3012,Z3012⟩⟩,⟨⟨Z477,(R Z4269 u84 84),Z7544,Z477⟩,⟨(R Z1437 u12 12),(R (R Z5080 u84 84) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2409 109),Z5852,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3208 u110 110),(R (R Z6650 u64 64) u108 108),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4548,Z7718,(R u80 (R u76 Z804 76) 80)⟩,⟨Z1606,(R Z5313 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z6098 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3427,(R Z6848 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R Z7208 u108 108),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R Z4782 u8 8),(R Z7850 u64 64),(R u93 Z1082 93)⟩,⟨Z1953,(R Z5456 u103 103),Z1953,Z1953⟩,⟨Z2893,(R Z6376 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z290,Z4130,(R Z7378 u108 108),Z290⟩,⟨Z1342,(R Z4858 u8 8),Z1342,Z1342⟩,⟨Z2198,Z5712,Z2198,Z2198⟩,⟨Z3042,Z6552,Z3042,Z3042⟩⟩,⟨⟨Z505,(R Z4304 u84 84),Z7580,Z505⟩,⟨(R u93 Z1487 93),Z5127,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),Z5988,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3261,Z6682,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4592 u103 103),(R Z7748 u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1733,(R Z5330 u84 84),Z1733,Z1733⟩,⟨Z2662,Z6146,Z2662,Z2662⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R Z7265 u108 108),(R u1 Z104 1)⟩,⟨Z1146,(R Z4800 u8 8),Z1146,Z1146⟩,⟨Z1996,Z5496,Z1996,Z1996⟩,⟨Z2963,Z6412,Z2963,Z2963⟩⟩,⟨⟨Z329,(R Z4160 u103 103),Z7493,Z329⟩,⟨Z1368,(R (R Z4877 u8 8) u103 103),Z1368,Z1368⟩,⟨Z2245,Z5755,Z2245,Z2245⟩,⟨Z3062,(R Z6584 u99 99),Z3062,Z3062⟩⟩,⟨⟨Z554,Z4347,(R Z7612 u108 108),Z554⟩,⟨(R u29 Z1505 29),Z5163,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),Z6020,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3315 u120 120),(R Z6757 u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z926,Z4652,(R (R Z7778 u99 99) u108 108),Z926⟩,⟨Z1763,(R (R Z5355 u84 84) u103 103),Z1763,Z1763⟩,⟨Z2734,Z6192,Z2734,Z2734⟩,⟨Z3596,(R Z7009 u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7092,(R u65 Z20 65)⟩,⟨(R Z986 u84 84),(R Z4751 u8 8),Z7804,(R Z986 u84 84)⟩,⟨Z1831,(R Z5388 u84 84),Z1831,Z1831⟩,⟨(R Z2786 u120 120),Z6242,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z182 76),(R Z3998 u8 8),(R Z7319 u64 64),(R u76 Z182 76)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4823 u8 8),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5592,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2992,Z6496,Z2992,Z2992⟩⟩,⟨⟨(R Z402 u88 88),Z4235,(R (R Z7532 u99 99) u108 108),(R Z402 u88 88)⟩,⟨Z1413,(R Z5057 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z5814,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3103 u108 108),Z6624,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4513,(R (R Z7704 u64 64) u99 99),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),Z5258,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2553 113),Z6072,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3357,(R Z6830 u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R Z7169 u64 64),(R u1 Z38 1)⟩,⟨Z1004,(R (R Z4768 u8 8) u84 84),(R (R Z7826 u64 64) u108 108),Z1004⟩,⟨(R (R Z1869 u99 99) u108 108),Z5421,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2839 u103 103),Z6288,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4031 u8 8),(R Z7361 u64 64),(R Z268 u8 8)⟩,⟨Z1304,(R Z4844 u8 8),Z1304,Z1304⟩,⟨(R u46 Z2153 46),Z5653,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3026,Z6528,Z3026,Z3026⟩⟩,⟨⟨(R u76 Z488 76),(R Z4275 u84 84),(R Z7548 u108 108),(R u76 Z488 76)⟩,⟨Z1443,(R Z5085 u84 84),Z1443,Z1443⟩,⟨(R u109 Z2421 109),Z5954,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6658,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4557 u103 103),Z7724,(R u80 (R u76 Z808 76) 80)⟩,⟨(R u80 Z1648 80),(R Z5317 u84 84),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2602 113),Z6108,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,(R Z6856 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3856,(R Z7220 u108 108),(R u65 Z70 65)⟩,⟨(R u24 Z1107 24),(R (R Z4787 u8 8) u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1962,Z5464,Z1962,Z1962⟩,⟨(R u113 Z2928 113),Z6384,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z294,Z4139,(R (R Z7382 u64 64) u108 108),Z294⟩,⟨Z1348,(R Z4862 u8 8),Z1348,Z1348⟩,⟨(R (R Z2211 u41 41) u47 47),Z5720,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨Z3046,Z6560,Z3046,Z3046⟩⟩,⟨⟨Z528,Z4314,Z7585,Z528⟩,⟨(R u93 Z1491 93),Z5139,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2498 49),(R Z5996 u99 99),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3294,Z6690,Z3294,Z3294⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4603,(R Z7758 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R Z5335 u84 84),Z1737,Z1737⟩,⟨(R (R Z2677 u84 84) u120 120),Z6156,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3506,(R Z6950 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3942 u103 103),(R Z7275 u108 108),(R u65 Z125 65)⟩,⟨(R u24 Z1155 24),(R Z4804 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2030,Z5532,Z2030,Z2030⟩,⟨Z2972,Z6420,Z2972,Z2972⟩⟩,⟨⟨Z347,Z4168,Z7498,Z347⟩,⟨Z1382,(R (R Z4882 u8 8) u103 103),Z1382,Z1382⟩,⟨Z2253,(R Z5767 u103 103),Z2253,Z2253⟩,⟨Z3072,(R Z6592 u99 99),Z3072,Z3072⟩⟩,⟨⟨(R u76 Z593 76),Z4362,Z7619,(R u76 Z593 76)⟩,⟨(R u93 Z1528 93),Z5177,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),(R Z6028 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3319,Z6795,Z3319,Z3319⟩⟩,⟨⟨(R Z932 u84 84),Z4664,(R Z7784 u99 99),(R Z932 u84 84)⟩,⟨Z1788,(R Z5363 u84 84),Z1788,Z1788⟩,⟨(R u56 Z2748 56),(R Z6200 u99 99),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3616,Z7029,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z7121 u108 108),(R u65 Z24 65)⟩,⟨Z992,(R Z4755 u8 8),Z7808,Z992⟩,⟨Z1835,(R (R Z5396 u84 84) u103 103),Z1835,Z1835⟩,⟨(R u56 Z2795 56),Z6256,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4007 u8 8),Z7326,(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4829 u8 8),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2082 u120 120),Z5608,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2996,Z6504,Z2996,Z2996⟩⟩,⟨⟨(R u65 Z440 65),(R Z4255 u84 84),(R Z7536 u99 99),(R u65 Z440 65)⟩,⟨Z1418,Z5071,Z1418,Z1418⟩,⟨(R u46 (R u45 Z2332 45) 46),(R Z5829 u103 103),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6632 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z724,Z4520,Z7709,Z724⟩,⟨(R u93 Z1580 93),Z5274,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),Z6080,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3375,Z6834,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R Z7181 u108 108),(R u1 Z42 1)⟩,⟨(R u24 Z1008 24),(R Z4772 u8 8),(R (R Z7832 u64 64) u108 108),(R u24 Z1008 24)⟩,⟨(R u109 Z1917 109),Z5425,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2846 56),Z6352,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z281,(R Z4042 u8 8),(R Z7365 u99 99),Z281⟩,⟨Z1321,(R Z4849 u8 8),Z1321,Z1321⟩,⟨Z2182,Z5669,Z2182,Z2182⟩,⟨Z3031,(R Z6536 u99 99),Z3031,Z3031⟩⟩,⟨⟨(R u76 Z497 76),(R Z4280 u84 84),Z7553,(R u76 Z497 76)⟩,⟨Z1452,Z5091,Z1452,Z1452⟩,⟨(R u46 Z2446 46),Z5962,(R u46 Z2446 46),(R u46 Z2446 46)⟩,⟨Z3243,Z6666,Z3243,Z3243⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4566,(R Z7731 u64 64),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5321 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),Z6126,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3467,(R Z6865 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,Z7242,(R u1 Z90 1)⟩,⟨Z1127,(R (R (R Z4791 u8 8) u84 84) u103 103),Z1127,Z1127⟩,⟨(R Z1971 u110 110),Z5471,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2942,Z6392,Z2942,Z2942⟩⟩,⟨⟨Z298,Z4146,Z7390,Z298⟩,⟨Z1353,(R (R Z4868 u8 8) u103 103),Z1353,Z1353⟩,⟨(R (R Z2236 u99 99) u108 108),Z5735,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3050,(R Z6568 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R Z536 u12 12),Z4326,(R Z7596 u64 64),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),Z5143,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z6004 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3302,(R Z6698 u64 64),Z3302,Z3302⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4619,(R Z7768 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,(R Z5342 u84 84),Z1753,Z1753⟩,⟨Z2681,(R Z6166 u64 64),Z2681,Z2681⟩,⟨Z3572,Z6954,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,(R Z3980 u8 8),Z7285,Z141⟩,⟨Z1187,(R Z4808 u8 8),Z1187,Z1187⟩,⟨Z2035,Z5550,Z2035,Z2035⟩,⟨Z2978,Z6428,Z2978,Z2978⟩⟩,⟨⟨(R Z351 u103 103),Z4180,Z7514,(R Z351 u103 103)⟩,⟨Z1395,(R Z4887 u8 8),Z1395,Z1395⟩,⟨(R Z2264 u12 12),Z5776,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3080,(R (R Z6600 u64 64) u99 99),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z599 76),Z4382,(R Z7629 u64 64),(R u76 Z599 76)⟩,⟨(R u93 Z1532 93),(R Z5193 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z6036,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3324,(R Z6799 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z941,Z4672,(R (R Z7790 u64 64) u99 99),Z941⟩,⟨Z1819,(R Z5373 u84 84),Z1819,Z1819⟩,⟨Z2768,Z6210,Z2768,Z2768⟩,⟨Z3632,Z7060,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7084,(R u1 Z4 1)⟩,⟨Z962,Z4687,(R Z7797 u108 108),Z962⟩,⟨Z1824,(R Z5379 u84 84),Z1824,Z1824⟩,⟨Z2779,Z6220,Z2779,Z2779⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z3987 u8 8) u84 84),Z7312,(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1196 u88 88),(R Z4815 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2044 56),(R Z5561 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2985,Z6438,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z384 80),Z4188,(R Z7521 u64 64),(R u80 Z384 80)⟩,⟨Z1406,(R Z4893 u8 8),Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R Z5791 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3089,Z6610,Z3089,Z3089⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4415,(R Z7696 u64 64),(R (R u76 Z615 76) u108 108)⟩,⟨Z1552,Z5215,Z1552,Z1552⟩,⟨(R u49 Z2530 49),Z6052,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,(R Z6809 u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R Z7145 u108 108),(R u65 Z29 65)⟩,⟨Z997,(R (R Z4760 u8 8) u103 103),(R Z7818 u108 108),Z997⟩,⟨Z1857,(R Z5405 u84 84),Z1857,Z1857⟩,⟨Z2828,Z6270,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z233 65),(R Z4016 u8 8),(R Z7346 u108 108),(R u65 Z233 65)⟩,⟨(R u29 Z1267 29),(R Z4837 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),Z5616,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3005,Z6514,Z3005,Z3005⟩⟩,⟨⟨Z455,(R Z4262 u84 84),Z7541,Z455⟩,⟨Z1428,(R Z5077 u84 84),Z1428,Z1428⟩,⟨(R u46 (R u45 Z2337 45) 46),Z5845,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨(R Z3205 u110 110),(R Z6644 u108 108),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u80 Z759 80),Z4536,(R Z7714 u108 108),(R u80 Z759 80)⟩,⟨(R u93 Z1593 93),Z5295,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),Z6090,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3417,Z6842,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,Z7205,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R Z4778 u8 8),Z7846,(R u93 Z1070 93)⟩,⟨Z1940,Z5440,Z1940,Z1940⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6366 u99 99),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z287,Z4123,Z7375,Z287⟩,⟨Z1333,(R Z4854 u8 8),Z1333,Z1333⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z5709 u103 103),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3037,Z6546,Z3037,Z3037⟩⟩,⟨⟨Z502,(R Z4294 u84 84),(R Z7560 u64 64),Z502⟩,⟨(R u93 Z1484 93),Z5104,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2481 80),Z5978,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3258,Z6676,Z3258,Z3258⟩⟩,⟨⟨(R u80 Z819 80),Z4586,(R Z7741 u108 108),(R u80 Z819 80)⟩,⟨Z1723,(R Z5327 u84 84),Z1723,Z1723⟩,⟨(R u56 Z2646 56),Z6138,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3495,Z6876,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R Z7259 u99 99),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),(R (R Z4797 u8 8) u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1983,(R Z5482 u103 103),Z1983,Z1983⟩,⟨Z2958,Z6406,Z2958,Z2958⟩⟩,⟨⟨Z320,Z4155,(R Z7397 u64 64),Z320⟩,⟨Z1358,(R Z4874 u8 8),Z1358,Z1358⟩,⟨(R Z2241 u99 99),Z5746,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3056,(R Z6578 u99 99),Z3056,Z3056⟩⟩,⟨⟨(R u76 Z546 76),(R Z4340 u103 103),(R Z7605 u108 108),(R u76 Z546 76)⟩,⟨(R u29 Z1502 29),Z5155,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),Z6014,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3312 u120 120),(R Z6708 u64 64),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z906,(R Z4644 u103 103),(R Z7774 u99 99),Z906⟩,⟨Z1760,(R Z5352 u84 84),Z1760,Z1760⟩,⟨(R u113 Z2719 113),Z6182,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3585,(R Z6994 u108 108),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R Z7088 u108 108),(R u1 Z11 1)⟩,⟨(R Z983 u84 84),Z4707,(R Z7801 u108 108),(R Z983 u84 84)⟩,⟨Z1828,(R Z5383 u84 84),Z1828,Z1828⟩,⟨(R Z2783 u120 120),(R Z6232 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z176 76),(R Z3992 u8 8),Z7316,(R u76 Z176 76)⟩,⟨Z1200,(R Z4819 u8 8),Z1200,Z1200⟩,⟨Z2069,Z5578,Z2069,Z2069⟩,⟨Z2989,(R Z6446 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z392,Z4216,Z7525,Z392⟩,⟨Z1410,(R Z4901 u8 8),Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z5808,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u108 108),Z6618,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4474,(R Z7700 u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z5234,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2550 113),(R Z6066 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,Z6813,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7153 u108 108),Z35⟩,⟨(R u24 Z1001 24),(R Z4765 u8 8),(R Z7823 u108 108),(R u24 Z1001 24)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5411 u84 84),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6278,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z255,(R Z4024 u8 8),Z7351,Z255⟩,⟨(R u93 Z1292 93),(R (R Z4841 u8 8) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,Z5635,Z2150,Z2150⟩,⟨Z3015,Z6522,Z3015,Z3015⟩⟩,⟨⟨Z478,(R Z4270 u84 84),(R Z7545 u64 64),Z478⟩,⟨(R Z1439 u12 12),(R Z5081 u84 84),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2411 109),Z5861,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3209 u110 110),(R (R Z6652 u64 64) u108 108),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u80 Z805 80),Z4551,Z7719,(R u80 Z805 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5314 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2589 49),(R Z6100 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3428,(R (R Z6849 u99 99) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3848,Z7209,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R (R Z4784 u8 8) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,Z5458,Z1956,Z1956⟩,⟨(R u49 Z2895 49),Z6378,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z291,Z4131,(R Z7379 u108 108),Z291⟩,⟨Z1343,(R Z4859 u8 8),Z1343,Z1343⟩,⟨Z2199,Z5715,Z2199,Z2199⟩,⟨Z3043,Z6554,Z3043,Z3043⟩⟩,⟨⟨Z510,(R Z4306 u84 84),(R Z7581 u108 108),Z510⟩,⟨(R u93 Z1488 93),Z5131,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),Z5990,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3263,Z6684,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z823 80),Z4595,(R Z7749 u108 108),(R u80 Z823 80)⟩,⟨Z1734,(R Z5331 u84 84),Z1734,Z1734⟩,⟨Z2668,Z6148,Z2668,Z2668⟩,⟨Z3501,Z6918,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R Z7272 u108 108),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),(R Z4801 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1998 u37 37) u47 47),(R Z5524 u103 103),(R (R Z1998 u37 37) u47 47),(R (R Z1998 u37 37) u47 47)⟩,⟨Z2965,(R Z6414 u99 99),Z2965,Z2965⟩⟩,⟨⟨Z332,Z4163,(R Z7494 u108 108),Z332⟩,⟨Z1369,(R (R Z4878 u8 8) u103 103),Z1369,Z1369⟩,⟨Z2247,(R Z5762 u103 103),Z2247,Z2247⟩,⟨Z3066,(R Z6586 u99 99),Z3066,Z3066⟩⟩,⟨⟨Z557,Z4348,(R Z7613 u108 108),Z557⟩,⟨(R u29 Z1506 29),(R Z5165 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),Z6022,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3316 u120 120),(R Z6772 u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z927,Z4655,(R (R Z7779 u99 99) u108 108),Z927⟩,⟨Z1770,(R Z5357 u84 84),Z1770,Z1770⟩,⟨(R u56 Z2736 56),Z6194,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3613,Z7010,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,Z7093,(R u65 Z21 65)⟩,⟨Z988,(R (R Z4752 u8 8) u84 84),Z7805,Z988⟩,⟨Z1832,(R Z5389 u84 84),Z1832,Z1832⟩,⟨Z2787,Z6244,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z185 76),(R Z3999 u8 8),Z7321,(R u76 Z185 76)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4824 u8 8),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R (R Z2079 u103 103) u120 120),Z5598,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2993,(R Z6498 u99 99),Z2993,Z2993⟩⟩,⟨⟨Z406,Z4244,(R Z7533 u99 99),Z406⟩,⟨Z1414,Z5058,Z1414,Z1414⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z5817 u103 103),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3104 u108 108),(R Z6626 u64 64),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u80 Z708 80),Z4515,(R Z7705 u108 108),(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),Z5259,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),(R Z6074 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3359,Z6831,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,Z7174,(R u1 Z39 1)⟩,⟨Z1005,(R Z4769 u8 8),(R (R Z7829 u64 64) u108 108),Z1005⟩,⟨(R Z1870 u108 108),Z5422,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2841 56),(R Z6290 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4032 u8 8),(R Z7362 u99 99),(R Z270 u8 8)⟩,⟨Z1307,(R Z4846 u8 8),Z1307,Z1307⟩,⟨Z2156,Z5654,Z2156,Z2156⟩,⟨Z3028,(R Z6530 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u76 Z489 76),(R Z4276 u84 84),(R Z7550 u108 108),(R u76 Z489 76)⟩,⟨(R u76 Z1445 76),(R Z5086 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2424 109),Z5956,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6660,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4560 u103 103),Z7725,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1651 80),(R Z5318 u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2603 113),Z6114,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,Z6857,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,Z7221,(R u65 Z71 65)⟩,⟨(R u24 Z1108 24),(R (R Z4788 u8 8) u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1963,(R Z5465 u103 103),Z1963,Z1963⟩,⟨(R u113 Z2933 113),Z6386,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z295,Z4140,Z7385,Z295⟩,⟨Z1349,(R Z4863 u8 8),Z1349,Z1349⟩,⟨(R (R Z2212 u41 41) u47 47),Z5722,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z3047,Z6562,Z3047,Z3047⟩⟩,⟨⟨Z531,Z4316,Z7586,Z531⟩,⟨(R u93 Z1492 93),(R Z5140 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z5998,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3296,Z6692,Z3296,Z3296⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4604,Z7761,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,(R Z5339 u84 84),Z1749,Z1749⟩,⟨(R Z2678 u84 84),Z6158,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3547,Z6951,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3946,(R (R Z7277 u64 64) u108 108),(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),(R (R Z4805 u8 8) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2031,Z5537,Z2031,Z2031⟩,⟨Z2973,(R Z6422 u108 108),Z2973,Z2973⟩⟩,⟨⟨(R Z348 u103 103),Z4171,(R Z7500 u64 64),(R Z348 u103 103)⟩,⟨Z1383,(R Z4883 u8 8),Z1383,Z1383⟩,⟨Z2254,Z5768,Z2254,Z2254⟩,⟨(R Z3075 u64 64),(R Z6594 u99 99),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4364,Z7620,(R u76 Z594 76)⟩,⟨(R u93 Z1529 93),Z5185,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,Z6030,Z2522,Z2522⟩,⟨Z3320,Z6796,Z3320,Z3320⟩⟩,⟨⟨(R Z933 u84 84),Z4667,(R Z7785 u99 99),(R Z933 u84 84)⟩,⟨Z1789,(R Z5366 u84 84),Z1789,Z1789⟩,⟨(R u56 Z2749 56),Z6202,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3618,Z7039,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R Z7127 u64 64),(R u65 Z25 65)⟩,⟨Z993,(R Z4756 u8 8),Z7810,Z993⟩,⟨Z1836,(R Z5397 u84 84),Z1836,Z1836⟩,⟨(R u56 Z2796 56),(R Z6258 u99 99),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4008 u8 8),Z7327,(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4831 u8 8),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u109 Z2110 109),Z5610,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2997,(R Z6506 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z441 65),(R Z4256 u84 84),(R Z7537 u99 99),(R u65 Z441 65)⟩,⟨Z1420,(R Z5073 u84 84),Z1420,Z1420⟩,⟨(R u46 (R u45 Z2333 45) 46),Z5840,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6634 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4527,Z7710,(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1581 93),Z5280,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),Z6082,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3382,(R Z6838 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,Z7182,(R u1 Z43 1)⟩,⟨Z1009,(R Z4773 u8 8),Z7833,Z1009⟩,⟨(R Z1920 u103 103),Z5430,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6358,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z282,(R Z4043 u8 8),(R Z7367 u99 99),Z282⟩,⟨Z1322,(R Z4850 u8 8),Z1322,Z1322⟩,⟨(R (R Z2183 u108 108) u110 110),Z5675,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3032,Z6538,Z3032,Z3032⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4284 u84 84) u103 103),Z7554,(R u76 Z498 76)⟩,⟨(R u76 Z1455 76),Z5093,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z5964,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3244,Z6668,Z3244,Z3244⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4568,(R Z7733 u99 99),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),Z6128,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3488,(R Z6866 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,Z7245,(R u1 Z91 1)⟩,⟨Z1128,(R (R Z4792 u8 8) u84 84),Z1128,Z1128⟩,⟨(R Z1972 u110 110),(R Z5473 u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2946,Z6394,Z2946,Z2946⟩⟩,⟨⟨Z299,Z4147,(R Z7391 u64 64),Z299⟩,⟨Z1354,(R Z4869 u8 8),Z1354,Z1354⟩,⟨(R (R Z2237 u99 99) u108 108),Z5736,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3051,(R Z6570 u99 99),Z3051,Z3051⟩⟩,⟨⟨(R u76 Z541 76),Z4332,(R (R Z7598 u99 99) u108 108),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),Z5145,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z6006,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3303,(R Z6700 u64 64),Z3303,Z3303⟩⟩,⟨⟨Z883,Z4620,(R (R Z7769 u99 99) u108 108),Z883⟩,⟨Z1754,(R Z5343 u84 84),Z1754,Z1754⟩,⟨(R u49 Z2682 49),(R Z6168 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3574,(R Z6958 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z3983 u8 8),Z7307,(R (R Z162 u8 8) u12 12)⟩,⟨Z1192,(R Z4810 u8 8),Z1192,Z1192⟩,⟨(R u56 Z2036 56),(R Z5551 u103 103),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2979,Z6430,Z2979,Z2979⟩⟩,⟨⟨(R Z352 u103 103),Z4182,(R Z7515 u108 108),(R Z352 u103 103)⟩,⟨Z1396,(R Z4888 u8 8),Z1396,Z1396⟩,⟨(R Z2266 u12 12),Z5777,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3082,(R Z6602 u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4388,(R Z7632 u64 64),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5198 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z6038,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,Z6800,Z3325,Z3325⟩⟩,⟨⟨Z945,Z4675,(R (R Z7793 u64 64) u99 99),Z945⟩,⟨Z1820,(R (R Z5374 u84 84) u103 103),Z1820,Z1820⟩,⟨Z2769,Z6212,Z2769,Z2769⟩,⟨Z3633,(R Z7061 u108 108),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7085,(R u1 Z5 1)⟩,⟨Z979,Z4692,(R Z7798 u108 108),Z979⟩,⟨Z1825,(R Z5380 u84 84),Z1825,Z1825⟩,⟨Z2780,Z6224,Z2780,Z2780⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z3988 u8 8) u84 84),(R Z7313 u108 108),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1197 u88 88),(R Z4816 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2047 56),Z5566,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2986,Z6440,Z2986,Z2986⟩⟩,⟨⟨Z386,(R Z4192 u84 84),(R Z7522 u99 99),Z386⟩,⟨Z1407,(R Z4895 u8 8),Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z5797,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3091,Z6612,Z3091,Z3091⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4429,(R Z7697 u99 99),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z5216,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),Z6058,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,Z6810,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3730,Z7148,(R u65 Z30 65)⟩,⟨Z998,(R Z4761 u8 8),(R Z7819 u108 108),Z998⟩,⟨Z1860,(R Z5407 u84 84),Z1860,Z1860⟩,⟨Z2831,Z6272,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4019 u8 8) u103 103),Z7347,(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),(R Z4838 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z5620,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3006,Z6516,Z3006,Z3006⟩⟩,⟨⟨Z459,(R Z4265 u84 84),Z7542,Z459⟩,⟨Z1431,(R Z5078 u84 84),Z1431,Z1431⟩,⟨(R u46 (R u45 Z2338 45) 46),Z5846,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3206,(R Z6646 u108 108),Z3206,Z3206⟩⟩,⟨⟨Z767,Z4546,(R Z7716 u108 108),Z767⟩,⟨(R u93 Z1594 93),Z5300,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),Z6092,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3422,Z6846,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7206 u99 99),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R Z4779 u8 8),(R Z7847 u64 64),(R u93 Z1076 93)⟩,⟨Z1943,Z5441,Z1943,Z1943⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6368 u99 99),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z288,(R Z4126 u84 84),(R Z7376 u64 64),Z288⟩,⟨Z1335,(R Z4856 u8 8),Z1335,Z1335⟩,⟨Z2189,Z5710,Z2189,Z2189⟩,⟨Z3038,Z6548,Z3038,Z3038⟩⟩,⟨⟨Z503,(R Z4295 u84 84),(R Z7563 u64 64),Z503⟩,⟨(R u93 Z1485 93),(R Z5107 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2482 u108 108) u110 110),Z5980,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3259,Z6678,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4588,Z7742,(R u80 (R u76 Z820 76) 80)⟩,⟨Z1729,(R Z5328 u84 84),Z1729,Z1729⟩,⟨(R u56 Z2647 56),Z6140,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3496,(R Z6877 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R Z7262 u99 99),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),(R (R Z4798 u8 8) u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1984,Z5488,Z1984,Z1984⟩,⟨Z2959,Z6408,Z2959,Z2959⟩⟩,⟨⟨(R Z321 u8 8),Z4156,Z7490,(R Z321 u8 8)⟩,⟨Z1359,(R Z4875 u8 8),Z1359,Z1359⟩,⟨Z2243,Z5751,Z2243,Z2243⟩,⟨Z3060,(R Z6580 u99 99),Z3060,Z3060⟩⟩,⟨⟨(R u76 Z547 76),Z4342,Z7606,(R u76 Z547 76)⟩,⟨(R u29 Z1503 29),Z5158,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),Z6016,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3313,(R Z6710 u64 64),Z3313,Z3313⟩⟩,⟨⟨Z907,Z4650,(R (R Z7775 u64 64) u99 99),Z907⟩,⟨Z1761,(R Z5353 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2720 113),Z6184,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3591,(R (R Z7002 u99 99) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7089,(R u1 Z18 1)⟩,⟨(R Z984 u84 84),Z4731,(R (R Z7802 u64 64) u108 108),(R Z984 u84 84)⟩,⟨Z1829,(R Z5385 u84 84),Z1829,Z1829⟩,⟨(R Z2784 u120 120),Z6238,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z178 76),(R Z3994 u8 8),Z7317,(R u76 Z178 76)⟩,⟨(R u24 Z1202 24),(R Z4820 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2071,Z5588,Z2071,Z2071⟩,⟨Z2990,(R Z6448 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z394 80),Z4228,(R Z7530 u64 64),(R u80 Z394 80)⟩,⟨Z1411,(R Z4902 u8 8),Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z5809,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3101 u108 108),Z6620,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z671,Z4476,(R Z7702 u99 99),Z671⟩,⟨(R u29 Z1564 29),Z5244,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2551 113),(R Z6068 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3353,(R Z6817 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7156 u108 108),(R u1 Z36 1)⟩,⟨(R u24 Z1002 24),(R Z4766 u8 8),(R Z7824 u108 108),(R u24 Z1002 24)⟩,⟨(R Z1867 u99 99),(R Z5415 u84 84),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6280,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z256,(R Z4027 u8 8),(R Z7352 u64 64),Z256⟩,⟨(R u93 Z1293 93),(R Z4842 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,Z5644,Z2151,Z2151⟩,⟨Z3018,Z6524,Z3018,Z3018⟩⟩,⟨⟨(R Z483 u12 12),(R Z4273 u84 84),(R Z7546 u108 108),(R Z483 u12 12)⟩,⟨Z1440,(R Z5082 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2412 109),Z5866,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3211,Z6654,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z806 80),Z4553,Z7720,(R u80 Z806 80)⟩,⟨(R u80 Z1642 80),(R Z5315 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2590 49),Z6102,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3430,(R Z6850 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7210,(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),(R (R Z4785 u8 8) u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1957,Z5459,Z1957,Z1957⟩,⟨(R u113 Z2921 113),Z6380,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z292,Z4132,(R Z7380 u108 108),Z292⟩,⟨Z1344,(R (R Z4860 u8 8) u103 103),Z1344,Z1344⟩,⟨Z2209,Z5716,Z2209,Z2209⟩,⟨Z3044,Z6556,Z3044,Z3044⟩⟩,⟨⟨Z512,(R Z4308 u84 84),Z7582,Z512⟩,⟨(R u93 Z1489 93),Z5136,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2494 49),Z5992,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3291,(R Z6686 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u80 Z827 80),Z4596,(R Z7750 u108 108),(R u80 Z827 80)⟩,⟨Z1735,(R (R Z5332 u84 84) u103 103),Z1735,Z1735⟩,⟨(R Z2675 u120 120),Z6150,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3503,(R Z6925 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z7273 u108 108),(R u65 Z116 65)⟩,⟨Z1148,(R Z4802 u8 8),Z1148,Z1148⟩,⟨(R (R Z1999 u37 37) u47 47),Z5526,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨Z2969,(R Z6416 u99 99),Z2969,Z2969⟩⟩,⟨⟨Z340,Z4164,Z7495,Z340⟩,⟨Z1370,(R (R Z4880 u8 8) u103 103),Z1370,Z1370⟩,⟨Z2248,(R Z5763 u103 103),Z2248,Z2248⟩,⟨Z3067,(R Z6588 u99 99),Z3067,Z3067⟩⟩,⟨⟨Z564,Z4352,(R Z7614 u108 108),Z564⟩,⟨(R u29 Z1507 29),Z5173,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3317,(R Z6778 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z930 u84 84),Z4656,(R (R (R Z7781 u64 64) u99 99) u108 108),(R Z930 u84 84)⟩,⟨Z1786,(R Z5358 u84 84),Z1786,Z1786⟩,⟨Z2742,Z6196,Z2742,Z2742⟩,⟨Z3614,(R Z7017 u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,Z7099,(R u65 Z22 65)⟩,⟨(R u24 Z990 24),(R Z4753 u8 8),Z7806,(R u24 Z990 24)⟩,⟨Z1833,(R (R Z5391 u84 84) u103 103),Z1833,Z1833⟩,⟨(R u56 Z2789 56),Z6250,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4002 u8 8),(R Z7323 u99 99),(R Z190 u84 84)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z4826 u8 8),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5603,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2994,(R Z6500 u99 99),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z408 1),Z4247,(R Z7534 u99 99),(R u1 Z408 1)⟩,⟨Z1415,Z5062,Z1415,Z1415⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z5820 u103 103),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6628 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z714,Z4516,Z7706,Z714⟩,⟨(R u29 Z1568 29),Z5261,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2555 113),(R Z6076 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3372,(R Z6832 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,Z7175,(R u1 Z40 1)⟩,⟨(R u24 Z1006 24),(R Z4770 u8 8),(R Z7830 u108 108),(R u24 Z1006 24)⟩,⟨(R u109 Z1905 109),(R Z5423 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2843 56),(R Z6292 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z276,(R Z4039 u8 8),(R (R Z7363 u99 99) u108 108),Z276⟩,⟨Z1311,(R Z4847 u8 8),Z1311,Z1311⟩,⟨(R Z2160 u41 41),Z5656,(R Z2160 u41 41),(R Z2160 u41 41)⟩,⟨Z3029,(R Z6532 u64 64),Z3029,Z3029⟩⟩,⟨⟨Z495,(R Z4277 u84 84),(R (R Z7551 u64 64) u108 108),Z495⟩,⟨(R u76 Z1449 76),(R Z5087 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2433 u103 103),Z5958,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6662,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4561,(R Z7726 u64 64),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1654 u88 88),(R (R Z5319 u84 84) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2605 113),Z6118,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,(R Z6862 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7239 u99 99),Z88⟩,⟨(R u24 Z1111 24),(R (R Z4789 u8 8) u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1966,Z5466,Z1966,Z1966⟩,⟨(R u113 Z2934 113),Z6388,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z296,Z4143,Z7386,Z296⟩,⟨Z1350,(R Z4865 u8 8),Z1350,Z1350⟩,⟨(R (R Z2215 u41 41) u47 47),Z5723,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨Z3048,Z6564,Z3048,Z3048⟩⟩,⟨⟨(R Z533 u12 12),Z4318,(R Z7587 u64 64),(R Z533 u12 12)⟩,⟨(R u93 Z1493 93),Z5141,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6000,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3297,Z6694,Z3297,Z3297⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4614,(R Z7762 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,(R Z5340 u84 84),Z1750,Z1750⟩,⟨(R (R Z2679 u84 84) u120 120),Z6162,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3563,(R Z6952 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3978 u8 8),Z7280,(R u65 Z128 65)⟩,⟨Z1167,(R Z4806 u8 8),Z1167,Z1167⟩,⟨Z2032,(R Z5543 u103 103),Z2032,Z2032⟩,⟨Z2975,(R Z6424 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R Z349 u103 103),Z4172,Z7512,(R Z349 u103 103)⟩,⟨Z1386,(R Z4884 u8 8),Z1386,Z1386⟩,⟨Z2259,Z5771,Z2259,Z2259⟩,⟨(R Z3077 u64 64),(R Z6596 u99 99),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4367,(R Z7622 u64 64),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1530 93),Z5186,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),Z6032,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,(R Z6797 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z934,Z4668,(R (R Z7786 u64 64) u99 99),Z934⟩,⟨Z1791,(R Z5368 u84 84),Z1791,Z1791⟩,⟨(R u56 Z2750 56),Z6204,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3619,Z7054,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R Z7137 u99 99),(R u65 Z26 65)⟩,⟨(R u24 Z994 24),(R Z4757 u8 8),(R Z7811 u64 64),(R u24 Z994 24)⟩,⟨Z1837,(R Z5400 u84 84),Z1837,Z1837⟩,⟨(R u56 Z2797 56),(R Z6260 u99 99),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4011 u8 8),(R Z7331 u64 64),(R u65 Z226 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4833 u8 8),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u109 Z2115 109),Z5611,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2998,(R Z6508 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z446 65),(R Z4258 u84 84),(R (R Z7538 u64 64) u99 99),(R u65 Z446 65)⟩,⟨Z1422,(R Z5074 u84 84),Z1422,Z1422⟩,⟨(R u46 (R u45 Z2334 45) 46),Z5841,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6636 u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4528,(R Z7711 u64 64),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1583 93),Z5282,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2575,Z6084,Z2575,Z2575⟩,⟨Z3384,(R Z6839 u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7185,(R u1 Z44 1)⟩,⟨Z1042,(R Z4775 u8 8),Z7835,Z1042⟩,⟨Z1924,Z5433,Z1924,Z1924⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6360,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z283,(R Z4044 u8 8),(R (R Z7369 u64 64) u99 99),Z283⟩,⟨Z1323,(R (R Z4851 u8 8) u103 103),Z1323,Z1323⟩,⟨(R (R Z2184 u108 108) u110 110),Z5690,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3033,Z6540,Z3033,Z3033⟩⟩,⟨⟨(R u76 Z499 76),(R Z4285 u84 84),Z7555,(R u76 Z499 76)⟩,⟨(R u76 Z1458 76),Z5095,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨Z2469,Z5966,Z2469,Z2469⟩,⟨Z3245,(R Z6670 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4578,(R (R Z7734 u99 99) u108 108),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5324 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2626 u99 99),Z6130,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3489,(R Z6867 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R Z7247 u64 64),(R u1 Z92 1)⟩,⟨Z1139,(R (R Z4793 u8 8) u84 84),Z1139,Z1139⟩,⟨(R Z1974 u110 110),Z5474,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2947,Z6396,Z2947,Z2947⟩⟩,⟨⟨Z300,Z4148,(R Z7394 u64 64),Z300⟩,⟨Z1355,(R Z4870 u8 8),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z5740,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3052,(R Z6572 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u76 Z542 76),Z4334,(R Z7599 u99 99),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),Z5146,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z6008,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3306,Z6702,Z3306,Z3306⟩⟩,⟨⟨Z894,(R Z4624 u103 103),(R Z7770 u99 99),Z894⟩,⟨Z1755,(R Z5345 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2708 113),Z6172,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3575,(R Z6991 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z3984 u8 8),Z7309,(R (R Z163 u8 8) u12 12)⟩,⟨Z1193,(R Z4811 u8 8),Z1193,Z1193⟩,⟨(R u56 Z2038 56),Z5554,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2982,Z6432,Z2982,Z2982⟩⟩,⟨⟨Z380,Z4183,Z7516,Z380⟩,⟨Z1401,(R Z4889 u8 8),Z1401,Z1401⟩,⟨(R Z2267 u12 12),Z5778,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3083,(R Z6604 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4390 u103 103),(R Z7688 u99 99),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1534 93),(R Z5199 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2527 49),Z6046,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,Z6801,Z3326,Z3326⟩⟩,⟨⟨Z957,Z4676,(R Z7794 u99 99),Z957⟩,⟨Z1821,(R Z5375 u84 84),Z1821,Z1821⟩,⟨Z2770,Z6214,Z2770,Z2770⟩,⟨Z3635,Z7066,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R Z7086 u99 99),(R u1 Z8 1)⟩,⟨Z980,Z4699,(R Z7799 u108 108),Z980⟩,⟨Z1826,(R Z5381 u84 84),Z1826,Z1826⟩,⟨(R Z2781 u120 120),Z6228,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z172 76),(R Z3990 u8 8),Z7314,(R u76 Z172 76)⟩,⟨(R Z1198 u88 88),(R Z4817 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2052 u8 8),Z5567,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2987,Z6442,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z388 80),Z4194,Z7523,(R u80 Z388 80)⟩,⟨Z1408,(R Z4896 u8 8),Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z5802,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,Z6614,Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4430,(R (R Z7698 u99 99) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5227 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),Z6060,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,(R Z6811 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R Z7151 u64 64),(R u65 Z32 65)⟩,⟨Z999,(R Z4762 u8 8),(R Z7821 u108 108),Z999⟩,⟨Z1863,(R Z5409 u84 84),Z1863,Z1863⟩,⟨(R (R Z2834 u103 103) u120 120),Z6274,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z244,(R (R Z4020 u8 8) u103 103),Z7348,Z244⟩,⟨(R u93 Z1286 93),(R Z4839 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R Z5629 u103 103),Z2133,Z2133⟩,⟨Z3009,Z6518,Z3009,Z3009⟩⟩,⟨⟨Z466,(R Z4266 u84 84),Z7543,Z466⟩,⟨(R Z1436 u12 12),(R Z5079 u84 84),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z5851,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨(R Z3207 u110 110),(R Z6648 u108 108),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z776,Z4547,(R (R Z7717 u64 64) u108 108),Z776⟩,⟨(R u93 Z1595 93),Z5310,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2587 49),Z6094,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3424,(R Z6847 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,Z7207,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R Z4781 u8 8),(R Z7848 u64 64),(R u93 Z1077 93)⟩,⟨Z1951,Z5454,Z1951,Z1951⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6374 u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z289,(R Z4128 u84 84),(R Z7377 u108 108),Z289⟩,⟨Z1341,(R Z4857 u8 8),Z1341,Z1341⟩,⟨Z2197,Z5711,Z2197,Z2197⟩,⟨Z3041,Z6550,Z3041,Z3041⟩⟩,⟨⟨Z504,(R Z4296 u84 84),(R Z7579 u99 99),Z504⟩,⟨(R u93 Z1486 93),Z5110,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z5986,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,Z6680,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4590 u103 103),(R Z7747 u64 64),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1730,(R Z5329 u84 84),Z1730,Z1730⟩,⟨Z2652,(R Z6142 u108 108),Z2652,Z2652⟩,⟨Z3498,(R Z6882 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R (R Z7264 u64 64) u99 99),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),(R Z4799 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,Z5492,Z1987,Z1987⟩,⟨Z2962,Z6410,Z2962,Z2962⟩⟩,⟨⟨(R Z323 u8 8),(R Z4159 u103 103),(R Z7492 u99 99),(R Z323 u8 8)⟩,⟨Z1360,(R (R Z4876 u8 8) u103 103),Z1360,Z1360⟩,⟨Z2244,(R Z5753 u103 103),Z2244,Z2244⟩,⟨Z3061,(R Z6582 u99 99),Z3061,Z3061⟩⟩,⟨⟨(R u76 Z548 76),Z4344,Z7608,(R u76 Z548 76)⟩,⟨(R u29 Z1504 29),Z5160,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),Z6018,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3314 u120 120),(R Z6712 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z908,Z4651,(R (R Z7776 u99 99) u108 108),Z908⟩,⟨Z1762,(R Z5354 u84 84),Z1762,Z1762⟩,⟨Z2731,Z6190,Z2731,Z2731⟩,⟨Z3593,(R Z7003 u99 99),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7091,(R u65 Z19 65)⟩,⟨(R Z985 u84 84),Z4732,Z7803,(R Z985 u84 84)⟩,⟨Z1830,(R Z5387 u84 84),Z1830,Z1830⟩,⟨Z2785,Z6240,Z2785,Z2785⟩⟩,⟨⟨Z180,(R Z3996 u8 8),Z7318,Z180⟩,⟨(R u24 Z1203 24),(R Z4821 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2074,Z5591,Z2074,Z2074⟩,⟨Z2991,Z6494,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z397 80),Z4232,(R Z7531 u99 99),(R u80 Z397 80)⟩,⟨Z1412,(R Z4903 u8 8),Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z5810,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3102 u108 108),Z6622,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u46 Z689 46),Z4495,(R Z7703 u99 99),(R u46 Z689 46)⟩,⟨(R u29 Z1565 29),Z5248,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2552 113),Z6070,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3355,Z6829,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7165,(R u1 Z37 1)⟩,⟨Z1003,(R Z4767 u8 8),(R Z7825 u108 108),Z1003⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5416 u84 84),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6284,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z267,(R Z4028 u8 8),(R Z7355 u108 108),Z267⟩,⟨(R u93 Z1299 93),(R Z4843 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2152,Z5645,Z2152,Z2152⟩,⟨Z3023,Z6526,Z3023,Z3023⟩⟩,⟨⟨(R u76 Z486 76),(R Z4274 u84 84),(R Z7547 u108 108),(R u76 Z486 76)⟩,⟨(R u76 Z1442 76),(R Z5083 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2420 109),Z5867,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6656,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4556,(R Z7722 u64 64),(R u80 Z807 80)⟩,⟨(R u80 Z1644 80),(R Z5316 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2591 49),Z6106,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3452,(R (R Z6855 u64 64) u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3855,(R Z7218 u99 99),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z4786 u8 8) u84 84),Z1095,Z1095⟩,⟨Z1960,Z5462,Z1960,Z1960⟩,⟨(R u113 Z2927 113),Z6382,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z293,Z4135,(R Z7381 u108 108),Z293⟩,⟨Z1347,(R Z4861 u8 8),Z1347,Z1347⟩,⟨(R (R Z2210 u41 41) u47 47),Z5718,(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,⟨Z3045,Z6558,Z3045,Z3045⟩⟩,⟨⟨Z525,(R Z4312 u84 84),Z7583,Z525⟩,⟨(R u93 Z1490 93),Z5138,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2496 49),(R Z5994 u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3293,(R Z6688 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4599,(R (R Z7753 u64 64) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R Z5333 u84 84),Z1736,Z1736⟩,⟨(R (R Z2676 u84 84) u120 120),Z6154,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3505,Z6946,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R Z7274 u108 108),(R u65 Z117 65)⟩,⟨(R u24 Z1154 24),(R Z4803 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2001 u37 37) u47 47),Z5527,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z2970,Z6418,Z2970,Z2970⟩⟩,⟨⟨Z343,Z4167,Z7496,Z343⟩,⟨Z1380,(R (R Z4881 u8 8) u103 103),Z1380,Z1380⟩,⟨Z2250,(R Z5765 u103 103),Z2250,Z2250⟩,⟨Z3068,(R Z6590 u99 99),Z3068,Z3068⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4358,(R (R Z7617 u64 64) u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1527 93),Z5176,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),(R Z6026 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3318,Z6793,Z3318,Z3318⟩⟩,⟨⟨(R Z931 u84 84),Z4663,(R Z7783 u99 99),(R Z931 u84 84)⟩,⟨Z1787,(R Z5360 u84 84),Z1787,Z1787⟩,⟨Z2743,(R Z6198 u99 99),Z2743,Z2743⟩,⟨Z3615,(R (R Z7021 u64 64) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R Z7106 u64 64),(R u65 Z23 65)⟩,⟨Z991,(R Z4754 u8 8),(R Z7807 u64 64),Z991⟩,⟨Z1834,(R (R Z5392 u84 84) u103 103),Z1834,Z1834⟩,⟨(R u56 Z2792 56),Z6252,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z194,(R Z4006 u8 8),Z7324,Z194⟩,⟨(R u24 Z1212 24),(R Z4827 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5606,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2995,Z6502,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z434 65),(R Z4254 u84 84),(R Z7535 u99 99),(R u65 Z434 65)⟩,⟨Z1417,Z5066,Z1417,Z1417⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z5823 u103 103),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6630 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z722 u110 110),Z4518,Z7708,(R Z722 u110 110)⟩,⟨(R u29 Z1569 29),Z5263,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2556 113),Z6078,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3373,Z6833,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R Z7179 u99 99),(R u1 Z41 1)⟩,⟨(R u24 Z1007 24),(R Z4771 u8 8),(R (R Z7831 u64 64) u108 108),(R u24 Z1007 24)⟩,⟨(R u109 Z1906 109),Z5424,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6350,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z277,(R Z4040 u8 8),(R Z7364 u99 99),Z277⟩,⟨Z1315,(R Z4848 u8 8),Z1315,Z1315⟩,⟨Z2170,Z5660,Z2170,Z2170⟩,⟨Z3030,(R Z6534 u99 99),Z3030,Z3030⟩⟩,⟨⟨(R u76 Z496 76),(R Z4278 u84 84),Z7552,(R u76 Z496 76)⟩,⟨(R u76 Z1451 76),Z5090,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2435,Z5960,Z2435,Z2435⟩,⟨Z3242,Z6664,Z3242,Z3242⟩⟩,⟨⟨(R u80 Z811 80),Z4564,(R Z7729 u64 64),(R u80 Z811 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5320 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),Z6120,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3465,(R Z6863 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,(R Z7241 u108 108),(R u1 Z89 1)⟩,⟨Z1114,(R (R Z4790 u8 8) u84 84),Z1114,Z1114⟩,⟨Z1969,Z5467,Z1969,Z1969⟩,⟨(R u113 Z2939 113),Z6390,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z297,Z4144,(R Z7387 u64 64),Z297⟩,⟨Z1351,(R Z4867 u8 8),Z1351,Z1351⟩,⟨Z2231,Z5732,Z2231,Z2231⟩,⟨Z3049,(R Z6566 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R Z534 u12 12),Z4322,(R Z7590 u108 108),(R Z534 u12 12)⟩,⟨(R u93 Z1494 93),Z5142,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R Z6002 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3300,Z6696,Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4616,(R Z7767 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,(R Z5341 u84 84),Z1751,Z1751⟩,⟨(R (R Z2680 u84 84) u120 120),Z6164,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3564,Z6953,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z3979 u8 8),(R Z7282 u64 64),(R Z139 u99 99)⟩,⟨Z1186,(R Z4807 u8 8),Z1186,Z1186⟩,⟨(R u56 Z2033 56),Z5545,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2976,Z6426,Z2976,Z2976⟩⟩,⟨⟨(R Z350 u103 103),Z4179,(R Z7513 u99 99),(R Z350 u103 103)⟩,⟨Z1394,(R Z4886 u8 8),Z1394,Z1394⟩,⟨Z2263,Z5772,Z2263,Z2263⟩,⟨Z3079,(R (R Z6598 u64 64) u99 99),Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4378,Z7625,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1531 93),Z5192,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z6034,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,Z6798,Z3323,Z3323⟩⟩,⟨⟨Z936,Z4671,(R Z7789 u99 99),Z936⟩,⟨Z1818,(R Z5370 u84 84),Z1818,Z1818⟩,⟨Z2754,(R Z6208 u108 108),Z2754,Z2754⟩,⟨Z3620,(R Z7059 u99 99),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,(R (R Z7138 u99 99) u108 108),(R u65 Z27 65)⟩,⟨(R u24 Z995 24),(R Z4758 u8 8),(R Z7814 u64 64),(R u24 Z995 24)⟩,⟨Z1838,(R Z5401 u84 84),Z1838,Z1838⟩,⟨Z2803,Z6262,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z227 65),(R Z4012 u8 8),(R Z7344 u99 99),(R u65 Z227 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4835 u8 8),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u109 Z2116 109),Z5614,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,Z6510,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),(R Z4260 u84 84),(R Z7539 u108 108),(R u65 Z447 65)⟩,⟨Z1424,(R Z5075 u84 84),Z1424,Z1424⟩,⟨(R u46 (R u45 Z2335 45) 46),Z5842,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3195,(R Z6638 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z755 80),Z4532,(R Z7712 u108 108),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),(R Z5291 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),Z6086,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3385,Z6840,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R Z7187 u64 64),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),(R (R Z4776 u8 8) u103 103),(R Z7841 u64 64),(R u29 Z1044 29)⟩,⟨Z1936,Z5434,Z1936,Z1936⟩,⟨(R u56 Z2852 56),Z6362,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z285,(R Z4047 u8 8),(R Z7370 u108 108),Z285⟩,⟨Z1327,(R Z4852 u8 8),Z1327,Z1327⟩,⟨(R (R Z2185 u108 108) u110 110),Z5699,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3034,(R Z6542 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u76 Z500 76),(R Z4288 u84 84),(R Z7556 u64 64),(R u76 Z500 76)⟩,⟨(R Z1461 u84 84),Z5099,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u80 Z2470 80),Z5974,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3246,(R Z6672 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u80 Z817 80),Z4580,(R Z7735 u99 99),(R u80 Z817 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5325 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R Z6134 u99 99),Z2628,Z2628⟩,⟨Z3491,(R (R Z6868 u64 64) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R Z7250 u108 108),(R u1 Z99 1)⟩,⟨Z1140,(R (R Z4794 u8 8) u84 84),Z1140,Z1140⟩,⟨(R Z1975 u110 110),Z5476,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2952,(R Z6398 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z314,Z4151,Z7395,Z314⟩,⟨Z1356,(R Z4871 u8 8),Z1356,Z1356⟩,⟨(R (R Z2239 u99 99) u108 108),Z5744,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3054,(R (R Z6574 u99 99) u108 108),Z3054,Z3054⟩⟩,⟨⟨(R u76 Z543 76),Z4336,(R Z7602 u99 99),(R u76 Z543 76)⟩,⟨(R u93 Z1499 93),Z5148,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),Z6010,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3309,Z6704,Z3309,Z3309⟩⟩,⟨⟨Z904,(R Z4628 u103 103),(R Z7771 u99 99),Z904⟩,⟨Z1756,(R Z5347 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2713 113),Z6178,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3581,(R Z6992 u99 99),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z3985 u8 8) u84 84),Z7310,(R Z164 u8 8)⟩,⟨Z1194,(R Z4812 u8 8),Z1194,Z1194⟩,⟨Z2041,(R Z5559 u103 103),Z2041,Z2041⟩,⟨Z2983,Z6434,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z381 80),Z4184,Z7517,(R u80 Z381 80)⟩,⟨Z1402,(R Z4891 u8 8),Z1402,Z1402⟩,⟨(R Z2268 u12 12),Z5780,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3085,Z6606,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z605 76),(R Z4392 u103 103),(R Z7690 u108 108),(R u76 Z605 76)⟩,⟨(R u93 Z1535 93),Z5211,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),Z6048,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,(R Z6805 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z959,Z4683,(R (R Z7795 u64 64) u99 99),Z959⟩,⟨Z1822,(R Z5376 u84 84),Z1822,Z1822⟩,⟨Z2777,Z6216,Z2777,Z2777⟩,⟨Z3637,(R Z7067 u64 64),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38193 ok38193)
