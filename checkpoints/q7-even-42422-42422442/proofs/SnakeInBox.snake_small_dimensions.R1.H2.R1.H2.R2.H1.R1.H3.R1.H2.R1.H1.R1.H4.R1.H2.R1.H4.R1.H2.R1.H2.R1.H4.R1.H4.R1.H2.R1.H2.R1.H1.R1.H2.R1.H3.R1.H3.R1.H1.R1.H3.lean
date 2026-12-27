import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s32460 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7986815065) (lf 1107962482066194444) (lf 155653)) (node (lf 972878684850651272) (lf 810742501865848876) (lf 6789194543922755797030) (lf 972878684850651272)) (node (lf 35737953558581) (lf 8265006123018195828766) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511405016791359471638) (lf 1008922872280514644) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 40134925950981) (lf 3375389) (lf 7969822180245194080270) (lf 40134925950981)) (node (lf 125906229502117) (lf 13087146062) (lf 9076870042139403075640) (lf 125906229502117)) (node (lf 1548445) (lf 116555749425192) (lf 1548445) (lf 1548445)) (node (lf 1810525) (lf 96760244731931) (lf 1810525) (lf 1810525))) (node (node (lf 5436088335) (lf 3342663) (lf 1107967979624333334) (lf 5436088335)) (node (lf 130303739125925) (lf 8264952076524132401176) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453701) (lf 1008901980485697582) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 630578716770140168) (lf 7852597349) (lf 7852597349))) (node (node (lf 84023517438318590189256710) (lf 819744752580083736) (lf 1107986671322202144) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 810733703289798684) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929432590) (lf 8265096208204882935862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906480301) (lf 7674593206973476683784) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1597587) (lf 16376496348) (lf 8707800028486463782924) (lf 1597587)) (node (lf 85837127663780156267462668) (lf 95668451278894) (lf 8707908129171172032550) (lf 85837127663780156267462668)) (node (lf 4362543129) (lf 963857190132301854) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061571270) (lf 792718755695558664) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 11476770955) (lf 3309861) (lf 8707908115977032499214) (lf 11476770955)) (node (lf 1035927981061849222) (lf 123153758814243) (lf 7969930297422576746566) (lf 1035927981061849222)) (node (lf 12819292319) (lf 810742499382820908) (lf 12819292319) (lf 12819292319)) (node (lf 1810589) (lf 792723704772952100) (lf 1810589) (lf 1810589))) (node (node (lf 10035389090458612383752) (lf 3473749) (lf 8707745990788493377558) (lf 10035389090458612383752)) (node (lf 1433647) (lf 83571340017688) (lf 1433647) (lf 1433647)) (node (lf 57730333810761) (lf 7527136372163099492404) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 7305550239107557474312) (lf 16443547813) (lf 16443547813))) (node (node (lf 118209782210711) (lf 85766403588124) (lf 1071971067906097184) (lf 118209782210711)) (node (lf 101716973740181) (lf 85770363273244) (lf 101716973740181) (lf 101716973740181)) (node (lf 7584096337) (lf 8265096213702441074752) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946225) (lf 7969822176946659196936) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 792711602964267022) (lf 13221568645)) (node (lf 999886538786652302) (lf 100066497904694) (lf 9076689893756261417008) (lf 999886538786652302)) (node (lf 516147) (lf 963865983540641832) (lf 516147) (lf 516147)) (node (lf 53332287332377) (lf 882790748511567884) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 112711552835717) (lf 3457327) (lf 1071938082556870676) (lf 112711552835717)) (node (lf 57728185999397) (lf 702645113209454616) (lf 8781713142954398154832) (lf 57728185999397)) (node (lf 680003) (lf 918828889500385324) (lf 680003) (lf 680003)) (node (lf 6510321745) (lf 1107976778201088038) (lf 6510321745) (lf 6510321745))) (node (node (lf 83418980732527781374738436) (lf 3408225) (lf 891802890870751264) (lf 83418980732527781374738436)) (node (lf 96218744414351) (lf 83571340345368) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 1008905279020580916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 6124994647185017716744) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759301641) (lf 89620667678748) (lf 7231871364596804927524) (lf 31337759301641)) (node (lf 9002857885867424645268) (lf 783713199668396062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 117653516173384) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225344864161882050265136) (lf 8560226073697495678984) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 4764917767) (lf 3408145) (lf 8560027918612425900046) (lf 4764917767)) (node (lf 4362346521) (lf 10939383880) (lf 7674728341350577111096) (lf 4362346521)) (node (lf 1548349) (lf 105557948629032) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 1071941932995690510) (lf 778323) (lf 778323))) (node (node (lf 96217938911371) (lf 3440955) (lf 8560262109091584475156) (lf 96217938911371)) (node (lf 26941055131685) (lf 83571339755544) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 819750794525327406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 936857584546742342) (lf 1925349) (lf 1925349))) (node (node (lf 117110136283269) (lf 3187075) (lf 828759092217905184) (lf 117110136283269)) (node (lf 7583703087) (lf 85770363011100) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 8265006136212335362102) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908966) (lf 1044909887320227848) (lf 1908966) (lf 1908966))) (node (node (lf 84628054252200188107194376) (lf 89620801781790) (lf 8560118002699601379364) (lf 84628054252200188107194376)) (node (lf 135802505339063) (lf 783713205037154334) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 954875278705459276) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 639588115048153100) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1138821) (lf 958553) (lf 8560036924712169029644) (lf 1138821)) (node (lf 1286299) (lf 94568939372588) (lf 9076590809066900946982) (lf 1286299)) (node (lf 35737953558553) (lf 954849988058873886) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415315) (lf 1008923972731666518) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 40134926082057) (lf 3490077) (lf 8560172033800502018062) (lf 40134926082057)) (node (lf 1026919682161262724) (lf 963886874261880899) (lf 8707755023276515573828) (lf 1026919682161262724)) (node (lf 4362592287) (lf 123152819290152) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 107756703186971) (lf 6241820749) (lf 6241820749))) (node (node (lf 5435924489) (lf 3375437) (lf 8560027923010472411158) (lf 5435924489)) (node (lf 130304007577765) (lf 819738699897421848) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852103) (lf 954858786031042606) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 6789032397843495747592) (lf 7315693605) (lf 7315693605))) (node (node (lf 87421443301523) (lf 918823944382414872) (lf 1044942872669356064) (lf 87421443301523)) (node (lf 8929043885775664726162) (lf 819740902544556060) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434573) (lf 963870384271835190) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574767) (lf 9076545756577952743432) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 1409359877) (lf 134156258083004) (lf 8707908114877520871436) (lf 1409359877)) (node (lf 990895282651873428) (lf 98960878886964) (lf 7674674293757002055728) (lf 990895282651873428)) (node (lf 106115288719513) (lf 783720896249823272) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061472918) (lf 936833943771676680) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 7453250302387237781643) (lf 3260711) (lf 675621310113693716) (lf 7453250302387237781643)) (node (lf 22542605918217) (lf 10939777136) (lf 8560262136579375169606) (lf 22542605918217)) (node (lf 96716463925156082222497824) (lf 819749698637578284) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8523620447) (lf 891802896575283236) (lf 8523620447) (lf 8523620447))) (node (node (lf 10134659219) (lf 3424599) (lf 9076734915458884042774) (lf 10134659219)) (node (lf 61026049777679) (lf 918817895323631640) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527527676485877828) (lf 864790092018352180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 8707502788712033533960) (lf 7047274567) (lf 7047274567))) (node (node (lf 7896026205551489900690) (lf 819740898585133084) (lf 1071975465952673824) (lf 7896026205551489900690)) (node (lf 103916265447589) (lf 918820094346887196) (lf 103916265447589) (lf 103916265447589)) (node (lf 1835217) (lf 963875880890449984) (lf 1835217) (lf 1835217)) (node (lf 7584211025) (lf 7305793433487435923464) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 972855590743441422) (lf 11074183301)) (node (lf 18144022470681) (lf 107215269199936) (lf 8781587024572645507120) (lf 18144022470681)) (node (lf 94905178124558540946620442) (lf 819754091852234792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973286937) (lf 698139315632504846) (lf 5973286937) (lf 5973286937))) (node (node (lf 918828891447050372) (lf 3391797) (lf 6789194534027151147028) (lf 918828891447050372)) (node (lf 57727649128457) (lf 711652308840333336) (lf 8707908156658962727000) (lf 57727649128457)) (node (lf 1728707) (lf 954857687458938924) (lf 1728707) (lf 1728707)) (node (lf 106389051217826615441096736) (lf 936845489918836784) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 99516071190675) (lf 3178857) (lf 1062939679260966944) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 7526983236581629083676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 8265096207105371308084) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 8559964864919107715080) (lf 15503777959) (lf 15503777959))) (node (node (lf 31338296188949) (lf 783715955963707422) (lf 8560036937906308562980) (lf 31338296188949)) (node (lf 65424767508503) (lf 86868935114782) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974708232082422267924) (lf 1008922871206674504) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662515) (lf 8560262102494514708488) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 6494001589552452780046) (lf 11208302727)) (node (lf 319523) (lf 117653516124227) (lf 7969885253729721565240) (lf 319523)) (node (lf 4094074925) (lf 1008911876090232872) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 936833944576983060) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95667109314694) (lf 3375425) (lf 9076843000750429503508) (lf 95667109314694)) (node (lf 59926672416805) (lf 8264916047727113371672) (lf 59926672416805) (lf 59926672416805)) (node (lf 56630687899719) (lf 819750797209681966) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925351) (lf 1107994370387132486) (lf 1925351) (lf 1925351))) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 972874282441244704) (lf 7822230218758660702340)) (node (lf 7583703085) (lf 774704906270769180) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132620) (lf 100060793208886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 6125057697579801018376) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715094462601) (lf 86869874860062) (lf 8560181053094384680996) (lf 101715094462601)) (node (lf 100617327796375) (lf 8264952079822667284510) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 1008918474234003532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259798) (lf 8707502790911056789516) (lf 135805928259798) (lf 135805928259798))))) (node (node (node (node (lf 1138823) (lf 7852466233) (lf 7969786150348663422988) (lf 1138823)) (node (lf 1286173) (lf 94568939765804) (lf 8707745999584586399782) (lf 1286173)) (node (lf 35737953542185) (lf 918821193858514974) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415303) (lf 96767426125872) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 9195012228) (lf 3440927) (lf 8560181040999756775438) (lf 9195012228)) (node (lf 88859811084653856798556166) (lf 116556688949315) (lf 8707800059272789360708) (lf 88859811084653856798556166)) (node (lf 8523341879) (lf 7895990184446622285868) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 118757658394656) (lf 15101305037) (lf 15101305037))) (node (node (lf 3288604681) (lf 3539277) (lf 9076545764274534137878) (lf 3288604681)) (node (lf 103915460010125) (lf 819738703521300504) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964745) (lf 1008901981559586862) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 8559919828922833928200) (lf 15906709733) (lf 15906709733))) (node (node (lf 100615582834823) (lf 89620399128600) (lf 972886377069330464) (lf 100615582834823)) (node (lf 64325255864357) (lf 8265006121918684200988) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965263) (lf 105558351347776) (lf 7583965263) (lf 7583965263)) (node (lf 16040935654) (lf 7674638242969750470664) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 2483134469) (lf 1040481) (lf 675618011578810382) (lf 2483134469)) (node (lf 18144022421519) (lf 98966986276916) (lf 9076626843361478115376) (lf 18144022421519)) (node (lf 864792845495992472) (lf 963864884028997672) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973401685) (lf 1098963530357309448) (lf 5973401685) (lf 5973401685))) (node (node (lf 3020136461) (lf 3457321) (lf 738671705165398036) (lf 3020136461)) (node (lf 57727649128487) (lf 702645107438092312) (lf 9076843028238220197958) (lf 57727649128487)) (node (lf 869299194305118384) (lf 864785694911365164) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376054815) (lf 792724804284579878) (lf 6376054815) (lf 6376054815))) (node (node (lf 14161207443) (lf 3359067) (lf 9076770944255903072278) (lf 14161207443)) (node (lf 97318524510375) (lf 83571340066840) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 963869282075738164) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 6493920521460625080328) (lf 7986798663) (lf 7986798663))) (node (node (lf 1253401) (lf 918820090991370268) (lf 1071984262045827104) (lf 1253401)) (node (lf 134702591025317) (lf 8265096193911231774748) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 105561572900928) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 8707745983091911983112) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1107963581577822222) (lf 1006706695)) (node (lf 53328528793625) (lf 963875879145463872) (lf 9076770958549554233392) (lf 53328528793625)) (node (lf 1548443) (lf 98963563118632) (lf 1548443) (lf 1548443)) (node (lf 1008925627905638552) (lf 747682759824424974) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 1171471) (lf 3359031) (lf 7969876226739257507860) (lf 1171471)) (node (lf 89464347826477860678565896) (lf 711652312464211992) (lf 8781713147352444665944) (lf 89464347826477860678565896)) (node (lf 97926681115941660810297348) (lf 94566456623148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764496) (lf 1107982273275625499) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 99516339658901) (lf 3244397) (lf 828753594659684384) (lf 99516339658901)) (node (lf 8781505959233624260750) (lf 8264852999531353325596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 963869284760207412) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584161833) (lf 738665108095631368) (lf 7584161833) (lf 7584161833))) (node (node (lf 48932092846101) (lf 819741998096760862) (lf 7305703376888051138596) (lf 48932092846101)) (node (lf 93694038668630720082395158) (lf 774706004842872862) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 117655261069384) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 9076770936559321677832) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13355835527) (lf 3293461) (lf 7231916388498450808846) (lf 13355835527)) (node (lf 1466531) (lf 8456306755) (lf 8560226100085774745656) (lf 1466531)) (node (lf 12953559213) (lf 117653516124200) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 891797948437413910) (lf 1810587) (lf 1810587))) (node (node (lf 1006739465) (lf 3195205) (lf 792716001010778134) (lf 1006739465)) (node (lf 90671650296583557193433100) (lf 7527055291976643887128) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 864786793483468846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 1044953871208480856) (lf 1990891) (lf 1990891))) (node (node (lf 17044108140563) (lf 734172511369134104) (lf 1098975073886666784) (lf 17044108140563)) (node (lf 106114751783085) (lf 783712105525526556) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523106831) (lf 100064014434358) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722466349) (lf 7674584199774221926408) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 119307280490633) (lf 105564055535656) (lf 8781587017975575740452) (lf 119307280490633)) (node (lf 135801968320663) (lf 819741998432305182) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 116556688949326) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805122822326) (lf 747674506507845644) (lf 135805122822326) (lf 135805122822326))))) (node (node (node (node (lf 1204363) (lf 7047159865) (lf 8560172032700990390284) (lf 1204363)) (node (lf 85835946946058649289785356) (lf 864786790463569966) (lf 8707800042780114944038) (lf 85835946946058649289785356)) (node (lf 3825639465) (lf 86869874950174) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 698140414741495816) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1138699) (lf 3178789) (lf 9076734911060837531662) (lf 1138699)) (node (lf 127005875364007) (lf 117660831432790) (lf 8707908145663846449220) (lf 127005875364007)) (node (lf 12953575607) (lf 7084360466799689891884) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 135247849324571) (lf 1810645) (lf 1810645))) (node (node (lf 10035244966473235529736) (lf 3539279) (lf 7305739397988488773654) (lf 10035244966473235529736)) (node (lf 8707655931444491223180) (lf 954846689523990552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 8264961099116549947444) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 6051171642093026263048) (lf 16443613413) (lf 16443613413))) (node (node (lf 118208171532435) (lf 734173611149213724) (lf 1107994367903711264) (lf 118208171532435)) (node (lf 93091568025198314593337380) (lf 85767142047772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 918839885556187200) (lf 6510223437) (lf 6510223437)) (node (lf 16040902830) (lf 8781442887394336833544) (lf 16040902830) (lf 16040902830)))) (node (node (node (lf 4630814725) (lf 925793) (lf 7674521152677973508110) (lf 4630814725)) (node (lf 86441664369572614550798350) (lf 963877534855512118) (lf 9076680886557006659632) (lf 86441664369572614550798350)) (node (lf 516157) (lf 819750793317302312) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 85221546655756) (lf 5973401673) (lf 5973401673))) (node (node (lf 95118293049483) (lf 3457325) (lf 882786895388737556) (lf 95118293049483)) (node (lf 31339370061861) (lf 702645109585575960) (lf 9076770976141740277840) (lf 31339370061861)) (node (lf 106115490054320) (lf 1008900880974020652) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101321431) (lf 936839992360697894) (lf 15101321431) (lf 15101321431))) (node (node (lf 46731190542357) (lf 3490139) (lf 747687700647411744) (lf 46731190542357)) (node (lf 97318524477583) (lf 954846692342661144) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 7822338320538517733428) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 8707529810309797806088) (lf 16577798375) (lf 16577798375))) (node (node (lf 48929945346069) (lf 963856087936163868) (lf 1108016358136594464) (lf 48929945346069)) (node (lf 9002857885867424759972) (lf 1008892085954936860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 1008918473160097864) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722499121) (lf 8560181037701221892104) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1543626759) (lf 3293449) (lf 7231862345302922264590) (lf 1543626759)) (node (lf 35736342732825) (lf 105564056043584) (lf 9076861030542101807152) (lf 35736342732825)) (node (lf 1466539) (lf 963870381587218472) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 891797947900542990) (lf 778333) (lf 778333))) (node (node (lf 5301985295) (lf 3506487) (lf 8560181044298291658772) (lf 5301985295)) (node (lf 11745452171) (lf 83567715876888) (lf 9076861061328427384936) (lf 11745452171)) (node (lf 1026937276964839618) (lf 7822230230848925761582) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123709823844560) (lf 936856485035114564) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 117110136316053) (lf 3539313) (lf 1044926379994693664) (lf 117110136316053)) (node (lf 3288719405) (lf 864776894657396764) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323589) (lf 864791188845625398) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638249700) (lf 882780298318970888) (lf 15638249700) (lf 15638249700))) (node (node (lf 48932092846089) (lf 107212987498526) (lf 8781442902787499622436) (lf 48932092846089)) (node (lf 101717107957927) (lf 783713201815928862) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307415701) (lf 8456634440) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443416757) (lf 8781713103371979554824) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1122313) (lf 3375385) (lf 8781442890692871716878) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 117653516173347) (lf 8707908139066776682552) (lf 88255274378863047984037892)) (node (lf 12685058205) (lf 112158642372648) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 1071941933532561430) (lf 1728715) (lf 1728715))) (node (node (lf 2214715401) (lf 3162439) (lf 972859988789952534) (lf 2214715401)) (node (lf 90673421238059478307602444) (lf 783709906502271000) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117661100425350) (lf 95665028399150) (lf 117661100425350) (lf 117661100425350)) (node (lf 1990819) (lf 1108015258960576620) (lf 1990819) (lf 1990819))) (node (node (lf 47832447000599) (lf 878288798956634136) (lf 936849882931986464) (lf 47832447000599)) (node (lf 12886352046) (lf 7822230220953321111580) (lf 12886352046) (lf 12886352046)) (node (lf 61028197523471) (lf 963870381587415094) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 9076536749378697986056) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972861642219094152) (lf 116553870016547) (lf 8707836070477622345764) (lf 972861642219094152)) (node (lf 9076626847213796245654) (lf 819742002056183838) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 123152819290190) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913369) (lf 972854491231813644) (lf 7986913369) (lf 7986913369)))))) (node (node (node (node (node (lf 155655) (lf 7986815033) (lf 6493992581253686394892) (lf 155655)) (node (lf 1269787) (lf 819749701120606252) (lf 7969786164642314584102) (lf 1269787)) (node (lf 31339772813353) (lf 864777997390446622) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215052822) (lf 1008922873220038740) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 2751668233) (lf 3391773) (lf 7305793436785970806798) (lf 2751668233)) (node (lf 810742502000967812) (lf 10939777102) (lf 7674737355146901635140) (lf 810742502000967812)) (node (lf 1564735) (lf 116556688949288) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 96767425511456) (lf 6510321749) (lf 6510321749))) (node (node (lf 5436219407) (lf 3375433) (lf 6125057705276382412822) (lf 5436219407)) (node (lf 130303739125901) (lf 810731503327019032) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964805) (lf 95665028448302) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 6051162634893771505672) (lf 7047258181) (lf 7047258181))) (node (node (lf 84023517546408279848181778) (lf 864774695835664408) (lf 891820483057057824) (lf 84023517546408279848181778)) (node (lf 12148170899) (lf 819740898920677404) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 954863184077553718) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 7969741112153366380552) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 7158066364012550996100) (lf 16376496316) (lf 9076734909961325903884) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 107214061568046) (lf 9076843010646034153510) (lf 103914386137229)) (node (lf 3825541145) (lf 1008893185466564638) (lf 3825541145) (lf 3825541145)) (node (lf 8191327264458147414166) (lf 828747552714588168) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 13624254603) (lf 3326245) (lf 9076842997451894620174) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 123156242088032) (lf 8560226107782356140102) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 819749695013699628) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 792723702625468452) (lf 1826911) (lf 1826911))) (node (node (lf 10035389090458612367368) (lf 3539285) (lf 7969885235038023893014) (lf 10035389090458612367368)) (node (lf 26941189316623) (lf 918817892102406168) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933703852041) (lf 864790089736650804) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 7674485120582419595272) (lf 15369543845) (lf 15369543845))) (node (node (lf 118209782145159) (lf 783715955829489692) (lf 1107999865461932064) (lf 118209782145159)) (node (lf 134702591025331) (lf 7822338307344378200092) (lf 134702591025331) (lf 134702591025331)) (node (lf 15034097868) (lf 954868681635692608) (lf 15034097868) (lf 15034097868)) (node (lf 7584211049) (lf 8560117987306438590472) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 828740400520101902) (lf 10000375941)) (node (lf 999903581552459926) (lf 100064014393398) (lf 7969930285327948841008) (lf 999903581552459926)) (node (lf 516139) (lf 1008901980485435432) (lf 516139) (lf 516139)) (node (lf 5973385289) (lf 891797947766325260) (lf 5973385289) (lf 5973385289))) (node (node (lf 112711552966797) (lf 3506479) (lf 1107966880112705556) (lf 112711552966797)) (node (lf 57727112224777) (lf 711652306692849688) (lf 9003074071839315427408) (lf 57727112224777)) (node (lf 1614019) (lf 918828890439909420) (lf 1614019) (lf 1614019)) (node (lf 53332287299617) (lf 828759098861748272) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 83418980840614172431630340) (lf 3473761) (lf 936838887815544864) (lf 83418980840614172431630340)) (node (lf 105015105872015) (lf 711654505716105244) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344237589254090412032012) (lf 98963563331636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 6789077433839769534472) (lf 16040911015) (lf 16040911015))) (node (node (lf 48929945346057) (lf 85770363232284) (lf 7305658340891777351716) (lf 48929945346057)) (node (lf 1499191) (lf 864777994169024542) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 123151745400904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 8707800026287440527368) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4765048839) (lf 3440913) (lf 8781388847497343172622) (lf 4765048839)) (node (lf 6509830169) (lf 5235081283) (lf 7969876246530466807864) (lf 6509830169)) (node (lf 4362575925) (lf 918839882200645672) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 1071934784895041550) (lf 778315) (lf 778315))) (node (node (lf 96217938911367) (lf 3473723) (lf 8707836061681529323540) (lf 96217938911367)) (node (lf 59926403964965) (lf 7084324427007554584600) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 819750794927980590) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 972886381565771846) (lf 1990885) (lf 1990885))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 882802288551657504) (lf 6641530511650192507012)) (node (lf 3288703017) (lf 774704902646890524) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 864791191529979958) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908964) (lf 1062924286098145288) (lf 1908964) (lf 1908964))) (node (node (lf 84122774184073) (lf 86868935335966) (lf 7674728330355460833316) (lf 84122774184073)) (node (lf 101717107859607) (lf 6715425577628246376478) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 954875279644983372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986667575) (lf 6051171644292049518604) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1204357) (lf 958521) (lf 8781397853597086302220) (lf 1204357)) (node (lf 1302683) (lf 963864884029186092) (lf 8560118003799113007142) (lf 1302683)) (node (lf 4362543159) (lf 86868935376926) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748119) (lf 117656200806486) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 79791760605869319544422404) (lf 3522845) (lf 8707745986390446866446) (lf 79791760605869319544422404)) (node (lf 8412526040113556504708) (lf 1008922875703066708) (lf 9076689904751377694788) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 123153758814248) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 107762541953056) (lf 6241820701) (lf 6241820701))) (node (node (lf 3288604685) (lf 3391821) (lf 9076536757075279380502) (lf 3288604685)) (node (lf 103915728511117) (lf 819738700300075032) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 954858786970566702) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 7305541231908302716936) (lf 7852564549) (lf 7852564549))) (node (node (lf 87421443301511) (lf 918817891968114712) (lf 1062957271447273504) (lf 87421443301511)) (node (lf 1482805) (lf 7527136358968959959068) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 1008906379606097974) (lf 5436465229) (lf 5436465229)) (node (lf 62129856700463) (lf 6789194527430081380360) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 2483101701) (lf 8523800687) (lf 9076842996352382992396) (lf 2483101701)) (node (lf 990895282651873420) (lf 1008905283517022260) (lf 7969822198936891752496) (lf 990895282651873420)) (node (lf 106115288703129) (lf 864785690750451752) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 972862740790706184) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1155085) (lf 3309863) (lf 6789077440436839301140) (lf 1155085)) (node (lf 57727112241189) (lf 8456634435) (lf 8707836089169320017990) (lf 57727112241189)) (node (lf 106115691389105) (lf 7822284272944942678060) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338079) (lf 936838892849070116) (lf 6510338079) (lf 6510338079))) (node (node (lf 12013707411) (lf 3473751) (lf 8560262110191096102934) (lf 12013707411)) (node (lf 91276186993368266130636814) (lf 954846689524039704) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 99135164195684672269221896) (lf 864790092957876276) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 9076437670186895654920) (lf 7047274535) (lf 7047274535))) (node (node (lf 7896026202252887867526) (lf 864780749122306076) (lf 1098997064119549984) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 85769423798300) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 963875881829974080) (lf 5839167571) (lf 5839167571)) (node (lf 7584210993) (lf 7674728314962298044424) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 1044913185855111182) (lf 13221666949)) (node (lf 2214846493) (lf 918839888039215168) (lf 8560262124484747264048) (lf 2214846493)) (node (lf 1564861) (lf 864790088797028392) (lf 1564861) (lf 1564861)) (node (lf 123709622509781) (lf 698140415144149006) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 918828892453707914) (lf 3424565) (lf 7969786154746709934100) (lf 918828892453707914)) (node (lf 57728185999369) (lf 7526983234382605828120) (lf 8781695132953935151192) (lf 57728185999369)) (node (lf 1613893) (lf 963864886713696300) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 1044931880975925296) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 117108257235091) (lf 3211625) (lf 1098968476816801824) (lf 117108257235091)) (node (lf 8781442908838841073806) (lf 711654508266242076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082885) (lf 954862084565925940) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 8707538817509052563464) (lf 1908841) (lf 1908841))) (node (node (lf 48930482233365) (lf 810737553727979550) (lf 8707610890496253411364) (lf 48930482233365)) (node (lf 30239992635415) (lf 86869874638878) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 116555749425224) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880243) (lf 8707836055084459556872) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 7305658328797149446158) (lf 13355786375)) (node (lf 1351843) (lf 117660831105096) (lf 8560181064089500958776) (lf 1351843)) (node (lf 4094074909) (lf 105560632983592) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 85222217744406) (lf 1827037) (lf 1827037))) (node (node (lf 95668115988618) (lf 3408193) (lf 9076861015148939018260) (lf 95668115988618)) (node (lf 59926672416781) (lf 774702706307989528) (lf 59926672416781) (lf 59926672416781)) (node (lf 47833655336967) (lf 819750798149206062) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990887) (lf 972891879123910736) (lf 1990887) (lf 1990887))) (node (node (lf 7822230220957683957892) (lf 3441023) (lf 1044931877552914464) (lf 7822230220957683957892)) (node (lf 4362477609) (lf 7084333436405832597532) (lf 4362477609) (lf 4362477609)) (node (lf 8707854107422429315212) (lf 963870381587365942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 6493992579054663139336) (lf 15906726059) (lf 15906726059))) (node (node (lf 119307280507017) (lf 94568939094056) (lf 7969930278730879074340) (lf 119307280507017)) (node (lf 135801968418967) (lf 810734801861902366) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1008918475173527628) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 666609712812425228) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 1204359) (lf 860249) (lf 7674674273965792755724) (lf 1204359)) (node (lf 18143888187405) (lf 810743601377476654) (lf 7674737338654227218470) (lf 18143888187405)) (node (lf 35737953542169) (lf 963857187447881758) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441649815) (lf 698134917183275016) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 83572078723204) (lf 3473695) (lf 7969930266636251168782) (lf 83572078723204)) (node (lf 88859811120682653817520134) (lf 117655261069379) (lf 9076734940747651481668) (lf 88859811120682653817520134)) (node (lf 4228243487) (lf 8264925065921484406828) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 127553751547936) (lf 1843421) (lf 1843421))) (node (node (lf 5436088329) (lf 3359055) (lf 6789194535126662774806) (lf 5436088329)) (node (lf 130303739076749) (lf 8265006119719660945432) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 1008901982499110958) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 8707493781512778776584) (lf 16443580645) (lf 16443580645))) (node (node (lf 118207768879239) (lf 83570400452632) (lf 1044943972181000224) (lf 118207768879239)) (node (lf 64325255864341) (lf 864776897878818844) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418185) (lf 105560633049152) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407344877742) (lf 7969786148149640167432) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4630618117) (lf 1040449) (lf 6051207674188580175886) (lf 4630618117)) (node (lf 86440483642843358226989070) (lf 98964502765620) (lf 7305793455477668479024) (lf 86440483642843358226989070)) (node (lf 101717040857240) (lf 1008900880973791272) (lf 101717040857240) (lf 101717040857240)) (node (lf 48934106603545) (lf 1107970729612066824) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 5167620109) (lf 3375405) (lf 747678904554356756) (lf 5167620109)) (node (lf 31338833174537) (lf 6346382606463792283672) (lf 9076861042636729712710) (lf 31338833174537)) (node (lf 106115624304824) (lf 918828887084433452) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523604047) (lf 828753601303609382) (lf 8523604047) (lf 8523604047))) (node (node (lf 1220629) (lf 3391835) (lf 8707908120375079010326) (lf 1220629)) (node (lf 97318524510351) (lf 7896161310237346398232) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 1008905279020531764) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 6789068426640514777096) (lf 7986798631) (lf 7986798631))) (node (node (lf 18143619768341) (lf 89620667285532) (lf 1099005860212703264) (lf 18143619768341)) (node (lf 134702591025301) (lf 954848890426392604) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 112155421147208) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695729) (lf 9076680864566774104072) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 6125057700878335901710) (lf 1543577607)) (node (lf 4362346527) (lf 105564055928896) (lf 8707908134668730171440) (lf 4362346527)) (node (lf 1564851) (lf 98964502642728) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638552) (lf 792718756098211854) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 2080497675) (lf 3408183) (lf 8560172037099036901396) (lf 2080497675)) (node (lf 1400875) (lf 810731499300388888) (lf 9076861052532334362712) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 6715425586424339398702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709958095064) (lf 1107982275759226928) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 117108525703317) (lf 3162479) (lf 891803990382395424) (lf 117108525703317)) (node (lf 1450033) (lf 711654510547943452) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 1008905280094470196) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129453998121) (lf 747672307484590088) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 31338296188937) (lf 864780749256523806) (lf 7674638258362913259556) (lf 31338296188937)) (node (lf 93696104730989123407855654) (lf 774706005782396958) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 117656200593480) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662517) (lf 8707908112678497615880) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11208417415) (lf 3162391) (lf 7674638246268285353998) (lf 11208417415)) (node (lf 1351717) (lf 13087260744) (lf 9076734934150581715000) (lf 1351717)) (node (lf 12953559197) (lf 123151745351720) (lf 12953559197) (lf 12953559197)) (node (lf 1827027) (lf 936833944711200790) (lf 1827027) (lf 1827027))) (node (node (lf 2214715405) (lf 3260741) (lf 828744798566613014) (lf 2214715405)) (node (lf 90673421238059478307651620) (lf 783709903281045528) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821735768159698950) (lf 864786794422992942) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 1108013062084804712) (lf 1925315) (lf 1925315))) (node (node (lf 17044108140551) (lf 702645109250031640) (lf 1107982273275625504) (lf 17044108140551)) (node (lf 105564995961004) (lf 810733699665920028) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028331806735) (lf 7896125297933001785398) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 7969732104954111623176) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 119309428007061) (lf 10939334696) (lf 9002947946860493013028) (lf 119309428007061)) (node (lf 7010591510958326464662) (lf 7896026205547059920926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 1008923970718318670) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 792710503452639244) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1335435) (lf 13872483031964266987576) (lf 7969885229540465754124) (lf 1335435)) (node (lf 85837127537679366701088780) (lf 918829992434565166) (lf 8560262118987189125158) (lf 85837127537679366701088780)) (node (lf 3825639449) (lf 954849989938020382) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 85221278220296) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 1006739467) (lf 3195173) (lf 8560262105793049591822) (lf 1006739467)) (node (lf 819750800901554310) (lf 123156241973344) (lf 9076843027138708570180) (lf 819750800901554310)) (node (lf 12953575599) (lf 810742495758942252) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 135250333057056) (lf 14832803997) (lf 14832803997))) (node (node (lf 10035389081661311385608) (lf 3375445) (lf 7969822184643240591382) (lf 10035389081661311385608)) (node (lf 8707709976289488486540) (lf 963853888912949272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745221) (lf 819754095744565300) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 6124958618387998687240) (lf 15906676933) (lf 15906676933))) (node (node (lf 118209782145171) (lf 711654507528044572) (lf 972891874627551264) (lf 118209782145171)) (node (lf 93091568025198314593337364) (lf 954848888547246108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965261) (lf 1008911876090347584) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 9076590792574226530312) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 9463472261) (lf 925761) (lf 7969669057857863204878) (lf 9463472261)) (node (lf 86441664369572064459407374) (lf 100066497790006) (lf 7969885249331675054128) (lf 86441664369572064459407374)) (node (lf 499763) (lf 864786790262095912) (lf 499763) (lf 499763)) (node (lf 48934106505241) (lf 738675560435449868) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 112710479093899) (lf 3506477) (lf 936830091722489876) (lf 112710479093899)) (node (lf 26940786647049) (lf 7895909108658213191704) (lf 8707908152260916215888) (lf 26940786647049)) (node (lf 565315) (lf 94565516771372) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 972868789379727398) (lf 15101321375) (lf 15101321375))) (node (node (lf 46732801155093) (lf 3539291) (lf 792723697592205344) (lf 46732801155093)) (node (lf 131403519221927) (lf 963853890657894424) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388872717) (lf 8265060178308352278580) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 9076464691784659927048) (lf 15638257863) (lf 15638257863))) (node (node (lf 18143619768329) (lf 963877533110681628) (lf 1108019656671526944) (lf 18143619768329)) (node (lf 9002857885867424759956) (lf 1008892086894460956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 112157702848584) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584161873) (lf 8707754990291166740488) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 7305649321597894688782) (lf 2617368583)) (node (lf 53328528777241) (lf 105561572532288) (lf 9003083061446384140336) (lf 53328528777241)) (node (lf 1466523) (lf 1008906378532012072) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 936833944174329870) (lf 761939) (lf 761939))) (node (node (lf 25840603750411) (lf 3522871) (lf 8707754996888236507156) (lf 25840603750411)) (node (lf 15772016811) (lf 963853888912687128) (lf 9076870068527682142312) (lf 15772016811)) (node (lf 954875284410613892) (lf 8264952088618760306734) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 876645) (lf 972885282054144068) (lf 876645) (lf 876645))) (node (node (lf 99516339626117) (lf 3252619) (lf 1062940778772611104) (lf 99516339626117)) (node (lf 62125695688749) (lf 954848888546983964) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724033677) (lf 7527136373262611120182) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638249700) (lf 891787497707929608) (lf 15638249700) (lf 15638249700))) (node (node (lf 84626873552489231146975240) (lf 918823944785068062) (lf 9002803831672416895012) (lf 84626873552489231146975240)) (node (lf 101717107957911) (lf 7895990176750040891422) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771093) (lf 1008918473160114252) (lf 134704738771093) (lf 134704738771093)) (node (lf 1103514964915290292) (lf 9003074032256896827400) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1677795335) (lf 3408153) (lf 9002803819577788989454) (lf 1677795335)) (node (lf 88255274414891845003001860) (lf 117653516173379) (lf 8781695115361749106744) (lf 88255274414891845003001860)) (node (lf 1548469) (lf 123151745400872) (lf 1548469) (lf 1548469)) (node (lf 1728667) (lf 1107970730551590934) (lf 1728667) (lf 1728667))) (node (node (lf 3288457225) (lf 3211591) (lf 1044917583901622294) (lf 3288457225)) (node (lf 97318390292645) (lf 6715425574329711493144) (lf 97318390292645) (lf 97318390292645)) (node (lf 126457193447558) (lf 95665967923246) (lf 126457193447558) (lf 126457193447558)) (node (lf 8929278100447367282850) (lf 1108016360619688046) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 47832446984211) (lf 89620398538776) (lf 972878680487821344) (lf 47832446984211)) (node (lf 12886352044) (lf 7896017197248293535772) (lf 12886352044) (lf 12886352044)) (node (lf 100949364644900102929465414) (lf 1008906378532208694) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 6494001586253917896712) (lf 15906676941) (lf 15906676941))) (node (node (lf 972878684850667668) (lf 13087146024) (lf 8707908128071660404772) (lf 972878684850667668)) (node (lf 9076653869361651826838) (lf 7527136360068471586846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 123153758814286) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974953) (lf 1044912086343483404) (lf 974953) (lf 974953)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7986683961) (lf 7674584201973245181964) (lf 77978150488493595035746308)) (node (lf 237595) (lf 864785697394393132) (lf 8560081975002093977638) (lf 237595)) (node (lf 31339772813337) (lf 864777998329970718) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038389123694614) (lf 116556689178708) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 4899151881) (lf 3440925) (lf 7674728318260832927758) (lf 4899151881)) (node (lf 1026919682631049378) (lf 8456355907) (lf 7969885260326791331908) (lf 1026919682631049378)) (node (lf 4362592311) (lf 117655261069352) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 96765278027808) (lf 6510321741) (lf 6510321741))) (node (node (lf 2214699017) (lf 3408201) (lf 6493992586751244533782) (lf 2214699017)) (node (lf 103915728511141) (lf 810731504266543128) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 95665967972398) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 6124949611188743929864) (lf 7047258149) (lf 7047258149))) (node (node (lf 84023517546404981246148614) (lf 83567716098072) (lf 936856480001851424) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 7896026204447548293148) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 8265105215404137693238) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1089541) (lf 16376365244) (lf 8560262104693537964044) (lf 1089541)) (node (lf 846763051944411276) (lf 95668451393582) (lf 9076861025044543668262) (lf 846763051944411276)) (node (lf 106115288719541) (lf 1008893186406088734) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 882790748243132424) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 11476787339) (lf 3162407) (lf 9076861011850404134926) (lf 11476787339)) (node (lf 26940786663461) (lf 123153758814275) (lf 8707800060372300988486) (lf 26940786663461)) (node (lf 864796144030826654) (lf 7896026213243641315372) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338135) (lf 828752501791981604) (lf 6510338135) (lf 6510338135))) (node (node (lf 1204243) (lf 3359063) (lf 8560181045397803286550) (lf 1204243)) (node (lf 61026184060967) (lf 8265060162915189489688) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 7822284277342989189172) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 7969633025762309292040) (lf 1892455) (lf 1892455))) (node (node (lf 6715326495144419672198) (lf 810733699330375708) (lf 1044953867785797664) (lf 6715326495144419672198)) (node (lf 134702322573477) (lf 8265060165114212745244) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712332) (lf 954868682575216704) (lf 1712332) (lf 1712332)) (node (lf 62129856913489) (lf 8707691939896383438856) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 891790796242812942) (lf 11074117765)) (node (lf 999903581552459918) (lf 107214598553654) (lf 8560226095687728234544) (lf 999903581552459918)) (node (lf 1007679) (lf 95665028186152) (lf 1007679) (lf 1007679)) (node (lf 5973385241) (lf 936833944040112140) (lf 5973385241) (lf 5973385241))) (node (node (lf 774704907278172292) (lf 3522863) (lf 6493992585651732906004) (lf 774704907278172292)) (node (lf 31339370061833) (lf 6420178589958019465240) (lf 9076861048134287851600) (lf 31339370061833)) (node (lf 1630403) (lf 94565516820524) (lf 1630403) (lf 1630403)) (node (lf 6510288929) (lf 882802294390292528) (lf 6510288929) (lf 6510288929))) (node (node (lf 83418980840616371656237060) (lf 3514795) (lf 972867685371379744) (lf 83418980840616371656237060)) (node (lf 131403384938639) (lf 6715326497336932417564) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 98964502855732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781959) (lf 7231799291609604079624) (lf 16577781959) (lf 16577781959))) (node (node (lf 48932092846103) (lf 89620801191966) (lf 7674593222366639472676) (lf 48932092846103)) (node (lf 31339772698647) (lf 86866250760222) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 7516831816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 8781587002582412951560) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9597689991) (lf 3457297) (lf 9002749776382260445198) (lf 9597689991)) (node (lf 6510092321) (lf 13086867528) (lf 8560172056890246201400) (lf 6510092321)) (node (lf 4362575917) (lf 105558351282216) (lf 4362575917) (lf 4362575917)) (node (lf 1007711) (lf 1107970730014720014) (lf 1007711) (lf 1007711))) (node (node (lf 783713206178758790) (lf 3506491) (lf 8707908119275567382548) (lf 783713206178758790)) (node (lf 33538393350181) (lf 774702703623634968) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834058006599) (lf 7896026214343152943150) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 1044943975603830854) (lf 1876163) (lf 1876163))) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 891809487940616224) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 8264916049926136627228) (lf 62125695672361) (lf 62125695672361)) (node (lf 8117504253868195217548) (lf 864791192469504054) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 1071931485487104008) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094462613) (lf 107212987826206) (lf 8560172045895129923620) (lf 101715094462613)) (node (lf 135802102669479) (lf 7084360459103108497438) (lf 135802102669479) (lf 135802102669479)) (node (lf 8117540287063797563540) (lf 963882477960216652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826975031351) (lf 6493893502061884063756) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1335429) (lf 7852597337) (lf 6789194529629104635916) (lf 1335429)) (node (lf 1269907) (lf 94568939651116) (lf 8707691956389057855526) (lf 1269907)) (node (lf 3825655849) (lf 86869874901022) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881991) (lf 123153758945376) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 83572078723204) (lf 3359007) (lf 7674737325460087685134) (lf 83572078723204)) (node (lf 1368103) (lf 116555749425219) (lf 7969930296323065118788) (lf 1368103)) (node (lf 4228309039) (lf 8456634408) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 108862053597216) (lf 6241755165) (lf 6241755165))) (node (node (lf 5436088333) (lf 3440973) (lf 6494001593950499291158) (lf 5436088333)) (node (lf 130304812916909) (lf 8264961083723387158552) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 963865985285799982) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 7674476113383164837896) (lf 7852564517) (lf 7852564517))) (node (node (lf 100615985504407) (lf 954846689523949592) (lf 1107993268392067104) (lf 100615985504407)) (node (lf 29140480991253) (lf 864776895597117468) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 1008906380545622070) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 7231916385199915925512) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 4630585349) (lf 115457101795695841518534718) (lf 9076861010750892507148) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 98966986162228) (lf 8560118009296671146032) (lf 8117414155484147122316)) (node (lf 864792845495992472) (lf 94562832187432) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777753) (lf 1044920334828765192) (lf 1777753) (lf 1777753))) (node (node (lf 5167489035) (lf 3326247) (lf 7969669061156398088212) (lf 5167489035)) (node (lf 31339370061863) (lf 13087260784) (lf 9076770970644182138950) (lf 31339370061863)) (node (lf 106115557171377) (lf 8265006130714777223212) (lf 106115557171377) (lf 106115557171377)) (node (lf 6376054863) (lf 972867689868099620) (lf 6376054863) (lf 6376054863))) (node (node (lf 14161191059) (lf 3490135) (lf 8707836062781040951318) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 1008889885857792024) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231115) (lf 918833285130944564) (lf 5302231115) (lf 5302231115)) (node (lf 7449927751) (lf 5534689829625983565832) (lf 7449927751) (lf 7449927751))) (node (node (lf 7896026205551489900678) (lf 864776894858919964) (lf 1108004263508508704) (lf 7896026205551489900678)) (node (lf 134702859493557) (lf 85770363322396) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430150867) (lf 1008911877164236864) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 7969876220142187741192) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 1062927584633028622) (lf 13221798021)) (node (lf 2214846489) (lf 105558351306816) (lf 8707836077074692112432) (lf 2214846489)) (node (lf 1548467) (lf 98960878764072) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 85221680873486) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7527046286980775231620) (lf 3473717) (lf 7969822183543728963604) (lf 7527046286980775231620)) (node (lf 89464347826477860678582308) (lf 711652309242986520) (lf 9003056061838852423768) (lf 89464347826477860678582308)) (node (lf 46734412161093) (lf 1008900882047959084) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961617) (lf 1071953478740197424) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 117108525670547) (lf 3309929) (lf 1107975676205760544) (lf 117108525670547)) (node (lf 8781505959783715651726) (lf 7822131141761518780444) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 954862085505450036) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584161893) (lf 8781325793804024987656) (lf 7584161893) (lf 7584161893))) (node (node (lf 31337759285257) (lf 810734798842003486) (lf 6789194542823244169252) (lf 31337759285257)) (node (lf 34638307581975) (lf 774706002158518302) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 116556688949320) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 8781623031379431981064) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 3195157) (lf 7969741115451901263886) (lf 10134610055)) (node (lf 1368227) (lf 7516782659) (lf 9076689898154307928120) (lf 1368227)) (node (lf 4094009373) (lf 105561572507688) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 738675561106538518) (lf 1810643) (lf 1810643))) (node (node (lf 95668115988614) (lf 3547567) (lf 738672804677025814) (lf 95668115988614)) (node (lf 59927477723173) (lf 774702707247513624) (lf 59927477723173) (lf 59927477723173)) (node (lf 98530627489893313900199942) (lf 864786791201767470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 1044949473161969744) (lf 1892547) (lf 1892547))) (node (node (lf 7822230220957885309060) (lf 3473791) (lf 1062946276330831904) (lf 7822230220957885309060)) (node (lf 7583703081) (lf 8264925057125391384604) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898083468) (lf 1008906378532159542) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 6789140484234552836104) (lf 16040943787) (lf 16040943787))) (node (node (lf 119309428007063) (lf 95668450738216) (lf 8560226089090658467876) (lf 119309428007063)) (node (lf 105015642742935) (lf 810734802801426462) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254343) (lf 112158642667596) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928128694) (lf 9076464693983683182604) (lf 135805928128694) (lf 135805928128694))))) (node (node (node (node (lf 1335431) (lf 860217) (lf 7305793435686459179020) (lf 1335431)) (node (lf 51129505521685) (lf 819750800632234030) (lf 8560181054193896308774) (lf 51129505521685)) (node (lf 4362543157) (lf 1008893184392675358) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 698136016694919176) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 10201669766) (lf 3490079) (lf 8560226076996030562318) (lf 10201669766)) (node (lf 88859811120685952352403462) (lf 117660831318102) (lf 8560262135479863541828) (lf 88859811120685952352403462)) (node (lf 8523341871) (lf 783720900679024684) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 130852286480416) (lf 15101304989) (lf 15101304989))) (node (node (lf 5436219401) (lf 3408207) (lf 7674638250666331865110) (lf 5436219401)) (node (lf 6936768500368374268044) (lf 864774698855563288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852101) (lf 95665968250926) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 9076428662987640897544) (lf 15638241477) (lf 15638241477))) (node (node (lf 118209782161559) (lf 89620399243288) (lf 1062958370958917664) (lf 118209782161559)) (node (lf 64324987297813) (lf 864776898818342940) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 105561572573248) (lf 5436448841) (lf 5436448841)) (node (lf 131407344877742) (lf 8560081958509419560968) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 2483200005) (lf 8523751521) (lf 6493929531958414721038) (lf 2483200005)) (node (lf 86441664234464075638292494) (lf 864791188510081078) (lf 7969876242132420296752) (lf 86441664234464075638292494)) (node (lf 105565532897432) (lf 94565516541992) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288983) (lf 698136016963354636) (lf 6510288983) (lf 6510288983))) (node (node (lf 5167751181) (lf 3391789) (lf 792714901499150356) (lf 5167751181)) (node (lf 57728185999399) (lf 6420169582758764707864) (lf 8560262142076933308496) (lf 57728185999399)) (node (lf 106115624304816) (lf 954857684640268332) (lf 106115624304816) (lf 106115624304816)) (node (lf 6375989279) (lf 882796796832153638) (lf 6375989279) (lf 6375989279))) (node (node (lf 46730922074131) (lf 3440987) (lf 9076843001849941131286) (lf 46730922074131)) (node (lf 131403519221931) (lf 8265096191712208519192) (lf 131403519221931) (lf 131403519221931)) (node (lf 1053954476615417994) (lf 98963563282484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 7969660047360073564168) (lf 6912794663) (lf 6912794663))) (node (node (lf 13745439023113) (lf 85767142006812) (lf 1108013059601661984) (lf 13745439023113)) (node (lf 134702322458773) (lf 963856089681149980) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 954875276826345544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194641) (lf 7674737322161552801800) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 6493992582353198022670) (lf 2617319431)) (node (lf 6509830175) (lf 105560633008192) (lf 8781695110963702595632) (lf 6509830175)) (node (lf 1564843) (lf 864791188308672552) (lf 1564843) (lf 1564843)) (node (lf 119311374647448) (lf 828747553117241358) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 3154370575) (lf 3424567) (lf 9076680871163843870740) (lf 3154370575)) (node (lf 3154485291) (lf 819738698689347608) (lf 8781713156148537688168) (lf 3154485291)) (node (lf 125908377247941) (lf 7084360467899201519662) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958095056) (lf 1107982273611743280) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 99516071190661) (lf 3285391) (lf 936839987327189024) (lf 99516071190661)) (node (lf 26941189365801) (lf 711654511487467548) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886871693) (lf 1008905281033994292) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047028777) (lf 792708304429383688) (lf 7047028777) (lf 7047028777))) (node (node (lf 48930482233353) (lf 864777994370547742) (lf 7969786163542802956324) (lf 48930482233353)) (node (lf 93696104730989123407855638) (lf 6641611579735509680158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237829) (lf 123152819290184) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443547861) (lf 8781695088973470040072) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13355901063) (lf 3211543) (lf 7969786151448175050766) (lf 13355901063)) (node (lf 29140078370853) (lf 112155421147203) (lf 8560262128882793775160) (lf 29140078370853)) (node (lf 1581245) (lf 7516782632) (lf 1581245) (lf 1581245)) (node (lf 1827019) (lf 972862741730230294) (lf 1827019) (lf 1827019))) (node (node (lf 3288457229) (lf 3293509) (lf 891795194289324054) (lf 3288457229)) (node (lf 90673421184014633310388236) (lf 8264925054926368129048) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127008023044231) (lf 918829986596061230) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925283) (lf 1108015258624950299) (lf 1925283) (lf 1925283))) (node (node (lf 30238650343447) (lf 878287699444989976) (lf 882806686598234144) (lf 30238650343447)) (node (lf 11879694508) (lf 7527082315773431414812) (lf 11879694508) (lf 11879694508)) (node (lf 61028197556295) (lf 918834387058524214) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726093) (lf 8560027915313891016712) (lf 15906726093) (lf 15906726093))) (node (node (lf 119309428007049) (lf 4832387112) (lf 9076734923155465437220) (lf 119309428007049)) (node (lf 9076653869361651925158) (lf 8264961087021922041886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 117655261069390) (lf 65426781003799) (lf 65426781003799)) (node (lf 974965) (lf 828739301008474124) (lf 974965) (lf 974965))))) (node (node (node (node (lf 1597579) (lf 1040507) (lf 8560181039900245147660) (lf 1597579)) (node (lf 85837127663781805736280084) (lf 107214061289518) (lf 8707836071577133973542) (lf 85837127663781805736280084)) (node (lf 35737953443865) (lf 954849990877544478) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804653068487) (lf 738675560167014408) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 80396297311661228071944203) (lf 3227941) (lf 8707836058382994440206) (lf 80396297311661228071944203)) (node (lf 1035927981531652258) (lf 123152819290179) (lf 8781713136357328388164) (lf 1035927981531652258)) (node (lf 12953575583) (lf 8264952087519248678956) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 135248185573408) (lf 1810637) (lf 1810637))) (node (node (lf 10035389090457404407816) (lf 3391829) (lf 9076626829067826954262) (lf 10035389090457404407816)) (node (lf 8707709974640019669132) (lf 1008889885857742872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166948361) (lf 819754096684089396) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 6493893499862860808200) (lf 15906676901) (lf 15906676901))) (node (node (lf 100615985488007) (lf 878288799225069596) (lf 1044949469739221024) (lf 100615985488007)) (node (lf 93091568025198314593222676) (lf 1008892084880998428) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223433) (lf 105560633098304) (lf 6510223433) (lf 6510223433)) (node (lf 7584211053) (lf 7231952413996934955016) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 10000343173) (lf 794689) (lf 738668406630514702) (lf 10000343173)) (node (lf 122606218043535) (lf 100063074869302) (lf 8560181059691454447664) (lf 122606218043535)) (node (lf 499755) (lf 95662343831592) (lf 499755) (lf 499755)) (node (lf 5973401625) (lf 792718755963994124) (lf 5973401625) (lf 5973401625))) (node (node (lf 95118293049477) (lf 3359023) (lf 972858889278324756) (lf 95118293049477)) (node (lf 57727649128485) (lf 8264843990133075312664) (lf 8781695128555888640080) (lf 57727649128485)) (node (lf 581699) (lf 94566456295468) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 1044926383417786406) (lf 14967038111) (lf 14967038111))) (node (node (lf 46732801187861) (lf 3318163) (lf 828752495148040224) (lf 46732801187861)) (node (lf 105015240155279) (lf 1008889886931681304) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132458639373) (lf 918833287546896436) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257831) (lf 675614713043927048) (lf 15638257831) (lf 15638257831))) (node (node (lf 31338296188951) (lf 89620667564060) (lf 6494001601647080685604) (lf 31338296188951)) (node (lf 9002839869819446395028) (lf 85770363600924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 112158642372680) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584161841) (lf 9076689871766028861448) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 4764852231) (lf 3457291) (lf 7674584203072756809742) (lf 4764852231)) (node (lf 4362346525) (lf 107215269642304) (lf 9076870037741356564528) (lf 4362346525)) (node (lf 1400987) (lf 100063074762792) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 972862741193359374) (lf 761931) (lf 761931))) (node (node (lf 43432789794827) (lf 3359035) (lf 9076689878363098628116) (lf 43432789794827)) (node (lf 8633859947400709554314) (lf 1008889885857480728) (lf 9076870070726705397868) (lf 8633859947400709554314)) (node (lf 1026932878448541828) (lf 810743597954924590) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 106994141370981130044981282) (lf 1044942876092203076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117108525670533) (lf 3375481) (lf 1071947978161569824) (lf 117108525670533)) (node (lf 3288719401) (lf 1008892084880736284) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323533) (lf 7822284278442500816950) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638249700) (lf 936823494652723208) (lf 15638249700) (lf 15638249700))) (node (node (lf 84628054252200188107210772) (lf 918821190502998046) (lf 9076590807967389319204) (lf 84628054252200188107210772)) (node (lf 135802102669491) (lf 8264925058224903012382) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 112158642389068) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 9076861008551869251592) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2751537159) (lf 3424537) (lf 9076590795872761413646) (lf 2751537159)) (node (lf 88255274414894044026257412) (lf 10939662414) (lf 9076843020541638803512) (lf 88255274414894044026257412)) (node (lf 12684992669) (lf 7516831784) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 90170355646496) (lf 1663131) (lf 1663131))) (node (node (lf 5435940873) (lf 3260743) (lf 1062931982679539734) (lf 5435940873)) (node (lf 97318390292621) (lf 7084360455804573614104) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575395639430) (lf 918829989951537198) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 5239505895649074839560) (lf 1876069) (lf 1876069))) (node (node (lf 47832447049751) (lf 774708756306296856) (lf 1044936275599491104) (lf 47832447049751)) (node (lf 1466419) (lf 8264952078723155656732) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 100063074959414) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 6789149491433807593480) (lf 15906676909) (lf 15906676909))) (node (node (lf 7969822186296669536392) (lf 10939777064) (lf 9076843009546522525732) (lf 7969822186296669536392)) (node (lf 9076653868811560468630) (lf 864777995108745246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 8456634446) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 974937) (lf 1062926485121400844) (lf 974937) (lf 974937)))))) (node (node (node (node (node (lf 1106053) (lf 958569) (lf 9076536751577721241612) (lf 1106053)) (node (lf 253979) (lf 94562832375852) (lf 8781442903887011250214) (lf 253979)) (node (lf 3825655861) (lf 86866653675550) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 1008923971792142422) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 4899282953) (lf 3473693) (lf 7969876223440722624526) (lf 4899282953)) (node (lf 1026915284114751620) (lf 13087260750) (lf 8560181070686570725444) (lf 1026915284114751620)) (node (lf 4362592303) (lf 117656200593448) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 101165472088096) (lf 6510321693) (lf 6510321693))) (node (node (lf 3288440841) (lf 3457353) (lf 7674584207470803320854) (lf 3288440841)) (node (lf 97318390243469) (lf 7084369463003828371480) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 8265096203806836424750) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 6493884492663606050824) (lf 7315693637) (lf 7315693637))) (node (node (lf 84023517546408279848181766) (lf 107212584845336) (lf 972885277557686304) (lf 84023517546408279848181766)) (node (lf 16308953267) (lf 819740901605031964) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412365) (lf 963870383332311094) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 8707610875103090622472) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 872488965) (lf 15839494332) (lf 8707836057283482812428) (lf 872488965)) (node (lf 990878240020267148) (lf 107214061682734) (lf 7305739412282139934768) (lf 990878240020267148)) (node (lf 101717107974297) (lf 86869875228702) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 891797947497889800) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 13624270987) (lf 3211559) (lf 9076870019049658892302) (lf 13624270987)) (node (lf 31338833174565) (lf 123158389571680) (lf 9076734941847163109446) (lf 31338833174565)) (node (lf 1581121) (lf 819749697698054188) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 882795697320525860) (lf 6510338127) (lf 6510338127))) (node (node (lf 1543675923) (lf 3408215) (lf 8707800033984021921814) (lf 1543675923)) (node (lf 61026184060943) (lf 918817894384107544) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745161) (lf 8265006135112823734324) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 8559928836122088685576) (lf 7449944167) (lf 7449944167))) (node (node (lf 7895918115861830975622) (lf 819744752848519196) (lf 1062968266563715104) (lf 7895918115861830975622)) (node (lf 134702322573461) (lf 918820093407363100) (lf 134702322573461) (lf 134702322573461)) (node (lf 15034097868) (lf 8265105220901695832128) (lf 15034097868) (lf 15034097868)) (node (lf 62129856913457) (lf 9076626821371245559816) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 936826793187606542) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 105557948653632) (lf 8707800048277673082928) (lf 8191210140077751713934)) (node (lf 417835) (lf 95665967710248) (lf 417835) (lf 417835)) (node (lf 6510288921) (lf 1044920335097200652) (lf 6510288921) (lf 6510288921))) (node (node (lf 918820095354028164) (lf 3375413) (lf 7674584206371291693076) (lf 918820095354028164)) (node (lf 57728186064937) (lf 7084261376612771282968) (lf 9076870055333542608976) (lf 57728186064937)) (node (lf 1663171) (lf 94566456344620) (lf 1663171) (lf 1663171)) (node (lf 6510223393) (lf 891809493645049904) (lf 6510223393) (lf 6510223393))) (node (node (lf 86321931657363) (lf 3195235) (lf 1044925280483049504) (lf 86321931657363)) (node (lf 7010555477762724118670) (lf 7084261378811794538524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 7896161325630509187124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 7969669054559328321544) (lf 16577781927) (lf 16577781927))) (node (node (lf 18143619751945) (lf 774708756708950046) (lf 7969741127546529169444) (lf 18143619751945)) (node (lf 65424767508519) (lf 86866653413406) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 8456355912) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 9076734907762302648328) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10134560903) (lf 3490065) (lf 9076536752677232869390) (lf 10134560903)) (node (lf 303139) (lf 116553870278723) (lf 9076680890955053170744) (lf 303139)) (node (lf 4362575901) (lf 954868679756480552) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 792718756500865044) (lf 680011) (lf 680011))) (node (node (lf 86871016292486) (lf 3350935) (lf 8781695095570539806740) (lf 86871016292486)) (node (lf 26941055082509) (lf 7527046284777389129752) (lf 26941055082509) (lf 26941055082509)) (node (lf 43435608825863) (lf 8264961095818015064110) (lf 43435608825863) (lf 43435608825863)) (node (lf 1876131) (lf 1071965573368102982) (lf 1876131) (lf 1876131))) (node (node (lf 7822230220957885309074) (lf 3359103) (lf 936845484885409824) (lf 7822230220957885309074)) (node (lf 4362477613) (lf 774704905331245084) (lf 4362477613) (lf 4362477613)) (node (lf 8707800064226900869260) (lf 918834384642572342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 1107960283042938888) (lf 16040960235) (lf 16040960235))) (node (node (lf 119307280507029) (lf 89620801896478) (lf 7674737337554715590692) (lf 119307280507029)) (node (lf 135802102669463) (lf 810734799177547806) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406036) (lf 963882478899740748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805189939383) (lf 7674485122781442850828) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1597573) (lf 7852597305) (lf 7674638245168773726220) (lf 1597573)) (node (lf 1269899) (lf 94565516730412) (lf 8560172046994641551398) (lf 1269899)) (node (lf 3825655833) (lf 918821192918990878) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881943) (lf 85221681618958) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 83572078723204) (lf 3408159) (lf 7969885230639977381902) (lf 83572078723204)) (node (lf 30239724216359) (lf 116559172321364) (lf 8560226106682844512324) (lf 30239724216359)) (node (lf 4228309023) (lf 7084333445201925619756) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 114359611818016) (lf 15101305045) (lf 15101305045))) (node (node (lf 5436219405) (lf 3457357) (lf 8560036930209727168534) (lf 5436219405)) (node (lf 130304007577741) (lf 819738702581776408) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745223) (lf 963865986225324078) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 7969624018563054534664) (lf 6778560549) (lf 6778560549))) (node (node (lf 118208171548823) (lf 963853888912908312) (lf 936857579513495584) (lf 118208171548823)) (node (lf 31339638464533) (lf 7822284264148849655836) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223439) (lf 100064014762038) (lf 6510223439) (lf 6510223439)) (node (lf 110620845065368920025317422) (lf 7305703361494888349704) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1409392645) (lf 1040497) (lf 6051198666989325418510) (lf 1409392645)) (node (lf 1302559) (lf 98963563241524) (lf 8781478938181588418608) (lf 1302559)) (node (lf 105565532897460) (lf 954857684640038952) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106603593) (lf 1071941932593037320) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 42334217674763) (lf 3424553) (lf 8707538824106122330132) (lf 42334217674763)) (node (lf 26940786663433) (lf 5829873772398985314328) (lf 8707908146763358076998) (lf 26940786663433)) (node (lf 869299194305118384) (lf 864785693971841068) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523604055) (lf 1044925283906158628) (lf 8523604055) (lf 8523604055))) (node (node (lf 12013723795) (lf 3539287) (lf 8781623039076013375510) (lf 12013723795)) (node (lf 91277957943850287122137102) (lf 83570400542744) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302214667) (lf 954862082686779444) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 666607513789169672) (lf 7449927719) (lf 7449927719))) (node (node (lf 7896026205551422750854) (lf 85766739353628) (lf 1062977062656868384) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 7896161312436369653788) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 1008911878103760960) (lf 14295916691) (lf 14295916691)) (node (lf 7584194665) (lf 8560172030501967134728) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1071934784021987342) (lf 1105927)) (node (lf 35736342749209) (lf 954868679756505152) (lf 8781623053369664536624) (lf 35736342749209)) (node (lf 1548459) (lf 954862082686615592) (lf 1548459) (lf 1548459)) (node (lf 123709622493337) (lf 738675560569667598) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 918828892453707908) (lf 3522869) (lf 7305793440084505690132) (lf 918828892453707908)) (node (lf 89464347826477860678582280) (lf 711652311524687896) (lf 9076843038133824847960) (lf 89464347826477860678582280)) (node (lf 97926681079912863791333380) (lf 1008900882987483180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 1098975076504469552) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86321931657349) (lf 3342697) (lf 792724797103849504) (lf 86321931657349)) (node (lf 8781505959783715618958) (lf 7895918118056491204636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 963869283820683316) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161865) (lf 9076473698983914684424) (lf 7584161865) (lf 7584161865))) (node (node (lf 48929945329673) (lf 819744752982736926) (lf 7231916400593078714404) (lf 48929945329673)) (node (lf 65424633159703) (lf 8264916051025648255006) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 1008923970718318664) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852433461) (lf 9002983960264349253640) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 8560036925811680657422) (lf 11208351879)) (node (lf 1400995) (lf 13087146056) (lf 7969930289725995352120) (lf 1400995)) (node (lf 12953559221) (lf 116553870278696) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 747682760361295894) (lf 1810635) (lf 1810635))) (node (node (lf 783713206178758790) (lf 3178821) (lf 747680004065984534) (lf 783713206178758790)) (node (lf 59926403915789) (lf 7084333434206809341976) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217785703672605851654) (lf 8265006131814288850990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 1071971070926241872) (lf 1892515) (lf 1892515))) (node (node (lf 1237015) (lf 3506559) (lf 1071953475719790624) (lf 1237015)) (node (lf 7583834161) (lf 783712104586002460) (lf 7583834161) (lf 7583834161)) (node (lf 61028331806791) (lf 100063074910262) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 7305649318299359805448) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 98966985670696) (lf 8707800041680603316260) (lf 101715094446217)) (node (lf 135802505322647) (lf 7084369466302363254814) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 116555749425230) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 738667307118886924) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1597575) (lf 729145) (lf 7969876222341210996748) (lf 1597575)) (node (lf 51129505521677) (lf 864786796906020910) (lf 8560226090190170095654) (lf 51129505521677)) (node (lf 31339638497305) (lf 86868935426078) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164807) (lf 698139315229851656) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 10201669764) (lf 3522847) (lf 8781587005880947834894) (lf 10201669764)) (node (lf 100617059360903) (lf 117656200593475) (lf 8707836088069808390212) (lf 100617059360903)) (node (lf 8523341855) (lf 783720901618548780) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 134150821412896) (lf 14832804045) (lf 14832804045))) (node (node (lf 5436219425) (lf 3457359) (lf 9076590800270807924758) (lf 5436219425)) (node (lf 8707709976289488486564) (lf 864774699795087384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 7084369478396991160372) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 639585916024897544) (lf 15638241445) (lf 15638241445))) (node (node (lf 100615985488019) (lf 83571339976728) (lf 1071965570347876384) (lf 100615985488019)) (node (lf 93089501971846011145191444) (lf 918820090991411228) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192781) (lf 918839884616663104) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040935598) (lf 8707655911099364409352) (lf 16040935598) (lf 16040935598)))) (node (node (node (lf 4630683653) (lf 8523751489) (lf 7305586271203111387150) (lf 4630683653)) (node (lf 86441664369572614550798358) (lf 100060390514742) (lf 8560172052492199690288) (lf 86441664369572614550798358)) (node (lf 105565532881048) (lf 94566456066088) (lf 105565532881048) (lf 105565532881048)) (node (lf 53332287348761) (lf 698139315498287116) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 42334217805837) (lf 3440941) (lf 828743699054985236) (lf 42334217805837)) (node (lf 57727112241161) (lf 7084252369413516525592) (lf 8707836094666878156880) (lf 57727112241161)) (node (lf 106115624272048) (lf 963864884029227052) (lf 106115624272048) (lf 106115624272048)) (node (lf 8523603999) (lf 891803996086911014) (lf 8523603999) (lf 8523603999))) (node (node (lf 29139004497941) (lf 3473755) (lf 9076861016248450646038) (lf 29139004497941)) (node (lf 105015240155303) (lf 954846691403137048) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 98964502806580) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 8559955857719852957704) (lf 16040927463) (lf 16040927463))) (node (node (lf 31337759301653) (lf 954848888547205148) (lf 1108015258624950304) (lf 31337759301653)) (node (lf 6936804533563976614036) (lf 963856090620674076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 963882476215304264) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 7969885227341442498568) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 6789140487533087719438) (lf 4764803079)) (node (lf 2214830105) (lf 107215269527616) (lf 8781713125362212110384) (lf 2214830105)) (node (lf 1564827) (lf 100060793061416) (lf 1564827) (lf 1564827)) (node (lf 123159866671256) (lf 882790748645785614) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 5301854223) (lf 3473719) (lf 7969885233938512265236) (lf 5301854223)) (node (lf 11745468587) (lf 864774695634141208) (lf 9003074085033454960744) (lf 11745468587)) (node (lf 117111747289221) (lf 810743595673223214) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062288) (lf 891820488761327684) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 117108257235077) (lf 3482023) (lf 972868784883023904) (lf 117108257235077)) (node (lf 35737416622125) (lf 774704900767809564) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301381) (lf 98964503134260) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 828737101985218568) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 48932092911641) (lf 86866250981406) (lf 8560081973902582349860) (lf 48932092911641)) (node (lf 93696104730988573316399126) (lf 6715398556030482104350) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771141) (lf 123153758814280) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547829) (lf 9076842994153359736840) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13356032135) (lf 3277079) (lf 8560081961807954444302) (lf 13356032135)) (node (lf 55528894308389) (lf 954875276826345539) (lf 9076770962947600744504) (lf 55528894308389)) (node (lf 12685058221) (lf 8456306728) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 1044920335768289302) (lf 1826971) (lf 1826971))) (node (node (lf 5435940877) (lf 3342661) (lf 936831191234117654) (lf 5435940877)) (node (lf 90673421238059478307651596) (lf 783709905562746904) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 126458200121538) (lf 95662746697774) (lf 126458200121538) (lf 126458200121538)) (node (lf 1990851) (lf 1108015261108060268) (lf 1990851) (lf 1990851))) (node (node (lf 47830836387863) (lf 711652308504789016) (lf 891813885987192864) (lf 47830836387863)) (node (lf 105564995961004) (lf 810733700068573212) (lf 105564995961004) (lf 105564995961004)) (node (lf 61029271330887) (lf 918834387998048310) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726061) (lf 8707601867903835865096) (lf 15906726061) (lf 15906726061))) (node (node (lf 828746454143238280) (lf 13086818344) (lf 8560262117887677497380) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 819742001116659742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 117656200593486) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986913385) (lf 936825693675978764) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1335443) (lf 16443613373) (lf 8707754992490189996044) (lf 1335443)) (node (lf 85837127663781805736280076) (lf 963865983540813870) (lf 8781623047872106397734) (lf 85837127663781805736280076)) (node (lf 4362543145) (lf 963857189192777758) (lf 4362543145) (lf 4362543145)) (node (lf 135804116066455) (lf 747682759421771784) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9597722763) (lf 3260709) (lf 8781623034677966864398) (lf 9597722763)) (node (lf 1035923583015338118) (lf 123158389456992) (lf 9076861041537218084932) (lf 1035923583015338118)) (node (lf 12819292335) (lf 810742498443296812) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 747687708499165220) (lf 14832738461) (lf 14832738461))) (node (node (lf 10035389090458612383756) (lf 3424597) (lf 7969876227838769135638) (lf 10035389090458612383756)) (node (lf 8707709976289488437388) (lf 83570400493592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 864790089333997620) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 6789041405042750504968) (lf 16443547845) (lf 16443547845))) (node (node (lf 118208171532423) (lf 89620666974236) (lf 1062963868517138464) (lf 118208171532423)) (node (lf 101716973740197) (lf 85769423749148) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965257) (lf 105561572622400) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 7674674271766769500168) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 11074084997) (lf 3162371) (lf 747675606019473422) (lf 11074084997)) (node (lf 855771350710796430) (lf 107214598438966) (lf 8781541988576371720240) (lf 855771350710796430)) (node (lf 1007677) (lf 95662746484776) (lf 1007677) (lf 1007677)) (node (lf 6510288981) (lf 828747552983023628) (lf 6510288981) (lf 6510288981))) (node (node (lf 112710479093893) (lf 3408175) (lf 1062930883167911956) (lf 112710479093893)) (node (lf 31338833158153) (lf 702645112269930520) (lf 9076843033735778336848) (lf 31338833158153)) (node (lf 614467) (lf 8265060173910305767468) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1071947981182058534) (lf 1843297) (lf 1843297))) (node (node (lf 83417800140907063963435012) (lf 3375457) (lf 882795691481792544) (lf 83417800140907063963435012)) (node (lf 131403519221903) (lf 1008889887871205400) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 918833288486420532) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 6051207670890045292552) (lf 16577847527) (lf 16577847527))) (node (node (lf 48930482233367) (lf 85769423708188) (lf 6789149506826970382372) (lf 48930482233367)) (node (lf 9002857884217955877012) (lf 774706000279437342) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 116553870327880) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129454063665) (lf 7969930263337716285448) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2617434119) (lf 3375377) (lf 7969732108252646506510) (lf 2617434119)) (node (lf 6509830173) (lf 112155286896707) (lf 7305793459875714990136) (lf 6509830173)) (node (lf 855787295240175770) (lf 100064014286888) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007709) (lf 1044920335231418382) (lf 1007709) (lf 1007709))) (node (node (lf 43433863667727) (lf 3391803) (lf 8707800032884510294036) (lf 43433863667727)) (node (lf 1417261) (lf 83570400231448) (lf 9076897092324469669996) (lf 1417261)) (node (lf 1026937276495052932) (lf 810743598894448686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 1071964473856475204) (lf 1892581) (lf 1892581))) (node (node (lf 117110136348821) (lf 3449251) (lf 1107976775717404704) (lf 117110136348821)) (node (lf 4362477615) (lf 85769423487004) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629957) (lf 7896071254737473241142) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638249700) (lf 972852292208558088) (lf 15638249700) (lf 15638249700))) (node (node (lf 84628054252200188107210760) (lf 963857187447791646) (lf 7674674287159932289060) (lf 84628054252200188107210760)) (node (lf 105015777091751) (lf 783713204097630238) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 8265096220299510841420) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800663) (lf 9076897037348888281096) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 4899020807) (lf 3473689) (lf 7305739393590442262542) (lf 4899020807)) (node (lf 99517413499013) (lf 7516831811) (lf 9076861034940148318264) (lf 99517413499013)) (node (lf 1548461) (lf 8456355880) (lf 1548461) (lf 1548461)) (node (lf 999920077649821850) (lf 91269867290656) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 3288604687) (lf 3293511) (lf 1071939182068498454) (lf 3288604687)) (node (lf 130304007577771) (lf 810731500642664472) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035945575395639430) (lf 963865983540903982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 5534653800828964536328) (lf 7315726437) (lf 7315726437))) (node (node (lf 84022336846697872777953286) (lf 783715955561054232) (lf 1098979471933243424) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 810733702350274588) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 100064014483510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 7305658325498614562824) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 972878684850667656) (lf 783720904101576748) (lf 9076861023945032040484) (lf 972878684850667656)) (node (lf 1515577) (lf 7822284265248361283614) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 963886876946251860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974905) (lf 1071933684510359564) (lf 974905) (lf 974905)))))))
set_option maxRecDepth 524288 in
private def p32460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53456350efa1de2cf412a8acea1df09341318c228db343c412b8abf04962b3a2a4c49b0a911b5e36c866b0dad23564af88d4968f1f8c3ef8b10958f1a6c970422b841208aa55bd0ef04ca098c12f8ab6955f2b1c130825304ba2aba563cb47156e092c5634b47849a095c5a3500f81fe03cc80753ff813e031a9fec20f0412031a9fdc09f01cd3f96080810d022e3f929fcc3a102c54fde24d84aea7eb1cd49f9c4bd09dd4fc625e806309e14fbe1c0845ea7db040479353eb809605929f4c26d0e861bea9f3c1310c1616d29f2c4510cfd4ede03293b69137226c9f1c96310ad4f863ab829127bf4c144a453dd91f2258442a53db8026006407353d985ae0d1a48fc95f123d4f5e5d9824b18354f56261804109bd4f4e5dc824b18454f46210840f1ac54f3e25d84cea79b258447c53cba7964f348ac82a5228d4f3615e82b122714f2e89d916b0556453a9e4c26704f14f1e033808ea78b04140898111201d42ae0e381bb03a642aa9e1c3470f294f0639b87589d233a6c74888011d254efe25d87030a2e133a9dec2ff08bd4eee3e3867ea7730e3c382803504f54ede16b80a501c94ed69da810f01ea411a9dacfe102063fda9d9c7d910494ec60948164a75f090c2518796819f063c35e82468197032c00480cea757166412a811ea61b128498653a9840e123c0ba8236a66f081c24980df04711f563ea87d10df5090e10582428a930b5c1b8834c8a8b151432e8548a2af17fc8a9c84b112143c655f824d16a543be8778abd04ba2c4a877c25704c22e4225cc69d104d05b641288270f8a1c6437d416782ce002c0b644b784d600fc39083b10511025e25c844b096d025604b8007012939ae033809490fb012c26d48438032004c35e80e689ff0014421884087e3028c2a780c881db01d407642a386e24cda0cac95f10f903b6262861f0e8a13fa03fc71509b101ee029805500ae01440278105020e01ec82290f522ca454c19c826d274a464c03f87472332200c8bb83e3053501fe9d2919304da4e9c151917707e2200c8cc407d8e0a09e203dc107020a014c02a8051009e131403d8e6b206243bc87883390e9203b427f93610d7a1284121407b820e041403e807b00fe0154028804f2756455c3a493ad274e06549d493a5275e412a0cac749274e4eb419c8195275f412440c9042a74f09b49d353ad898a4e1a9d5d375229d065613687490672412c0ca939ea7534d843a484c501da068427f53a787c60a820cac195054121c62ed8652908b228409f85dd908a21c22e8c5d10bba19fa9d2c26d0e7a0a7a9d1c7450f8a0f9c3f753a1870e117a9cfc4c50e7613f295cc38107e949ce0258168a4df4ae49379271100249ca95cd2b9256a201495f52b99032200c95c539b825206aa0cac19515b1455e027939d2736455a9cec4c527154e6e027938922b213149ce84ff0e8a4e6a9cec04f2712456430f939b9002457a9ccc4c304d6013401153978b5a19fa4a9c96112a54e56730867ea7274e3c4a553918e46013426e48f5927a23d29c7c96311354e363e287eea717184c27c53898e764e029c3c61309f9228e095845e9093212445140a9841e02a219bc3370662117a9c2c0a701cd4e0e26284f8a703131427d537f8e824df63a48348a6eb13149ba536da692394a446d36d11194dee2be9379909a224a980c0190349245e9808916a6ef1d9c3c853758e9213ea9b9c26d05454dc609781a4a5d31a54974536f88fa08a29b6c969127d055e0ae814d0045052e0a58157004508a634d8228a6d71a5c2f253698e8a4d9e26284fea6cb13149b1c74909fd4d4e1049352a6c309b43a482a2a6bf11cc25a535d88ea12d29a8c20926a1244e4b4891292b723cc437c95510dd25464ad8950919f1e04666485190a2233a9adc69308f6209a9acc96311e14d5e3a482a0924b25a4492535590ce2502426c84d122d22d64b288b4925b2514496484b909624a29a3c209268d4d4e34f935188e608aa9a7c8f5127a22829a6c47126614bae34f92eaa697232c4af8884a68f1a849a353498416083c0735347890208aa9a2c73f0f214d0e16b8348a6831ce43ac51b38fc246e28d5c6df0fd51d8e3b1880d101e45ea3b1d17d102246923b0c7610dbe1d8a8bfd17f235620648d9533f8dd61bc43c8533d8dbe1b843c8533b892e2fc299cc24b18194cde23884aea66b0ff422c8350a66709bc138845ea6630b5c18d532f8a6619fa996c47f0f0220a2995c065012200240735329909a219408f488391d6219e4b28882909f213c43353278aba0c5a992c0e304894c8e0988242919325944645321898e132433f531f86fe0e6a98ec6310b56171a98dc5ab0bfd4c66060827f06394c5e1c0931585ae11dc22f531388f20544970485390a624942ff53118456089c23c8168a61f0dfc1ea530d84160634121530b8e261d62984c71f09bd4c1e44c930592c222923ccc0df26091e5e3cb86e90f314c163c5904ea607035482040eb81d6004407648c590a22312980c95712d94bfe19692fd92da23064ab88c0917b25a445e52fb8252008a97cc20b04894bde2d685e6a5eb019407352f391d24bc64b4888ca5df25bc44ac9451129259e4b48966a5db11bc25752eb8412030c974c47d045522264278888a5cf0814058821f25cb047c971c88312ca2182114c20902a608a2970c2090451) (ReplayFast.packedGroup 6 0x12f4a4885eb09e223fc49e88ab11f6258c478951d238a09a4148944d0001516e3b5949a80030c848f68729097a3dc402b84f111f2258442a88fb12c623c404580250002511ca22945b045e0354a61551d9ee2479c25e826d07ca1d1c15094b5800e01bc82e945b2969546e23d845ea92353dca4895152a330f9c3f6541184d253741949410a923479ca8a9519238a441c7b8944d220e546ca8a8f7100ae47b4045802d005252448f1551ba3da216449e88ab286a0f0c3f654f3a3da1cfca79551987ca1fb2a8bc73f2909516ea3a91d31ee247b4008945928b6403aa8ad1ed102a477aa89c81323d94d5e1369356aa2300a40e7808aaa1f17bc278462984d218a2a86c07509f1541e02a950704da4712a85c5fb126b19a4494c92912be24d2a84c61128c9541e02a8053238a441c9abc3e326ad54160389366aa071c0c39387a70ead54063fb91f4a9ff11bc25a5491a18e51a43e2871f292152263a39488a9fb200c8fa54fb8f7a47b2a7cc81523d953de8fa94f58ff647b2a79d38d28d153c609381b9030918760f794ce8c2f187430b54ef80e24feaa16c05f285953b634b85e6a9d71cec27dc4c500d613eaa74c0410121539e2eb8654a93b1c54a3fc5d928fd23764b488dd089151d6a4e8f708e171c2c9ea91e290db09a41579474827f12f427888fd12aa21dc47d896310da049ca22818504960f0c09f838b086553963e287e8a9c7120497054e1845e03aaa6cd4d91ee1537e388948a81a7034c00254dd8e5a15e49f954dba9463dc2a6cc06f2945535e1e2947ca9ab07c4a6751ed8ec247b2a69c26d26ad53460f18092a99f00f404654cd84624172a65d0c70366450a0a0c033024e16f41098140a993130c26f54c78d36089aa62c459068d530e924905ca98300ec04854218e7a5082a5fc96110e552f61e28292a943130c02394a08e1717642ed870b23c552ee1d985db0fb552e6199845ea96f1cf43af54b581e24012a59c4ad06f552c60938184a95f0ce49d254ad8dda1bbc01154ab87b6117aa54c32101d1529e25e83cf288251f4a31d46311fd529619c94a3a0ba03e48a154a18ac61372a4fc5610aa619fa30bc6170cfd52760889142a9370ccc17f80a505b91c2e38591f2a9331f2422f49478cea1b5236ec963128e1b7240fc783103e4ef2a4bc7112681525613682a0a9271ceca1054918bc20ecc3ed548f8e765236388875aa9171d9c3c1548987ca0a82a43c4bb005a1342a42c7670f294e6e0f2939aa8ff130ca3f547b8f8a51eaa41c867111d520616d845ea7c74f8c478473384d21ccc1e78292a8ff012c26f547b8fb616dc2eb947aa8fb09a439a8292a74f1cf49d3547b89a2478aa3cc17f000a08bc04c80dd01de4172a3bc4c30e2a137aa3ac3230521504647f946305211cc625e87310bda13c2807d4112286403ca3b8f7100d6479c2879474a8ef03e4289905d00e2479a807d411201e3dc44099475a3d651cea2791f3101e477ca2ec1f50129403e8a191ef009e03e482e806f00e201b48e2900f23ce0adca39896112925172a39c4bd04d2441c45288f92862512c27883c323ea51c62f587eca8df001c00b871f0bae137aa1fc5d902c950468f7804f23c650447b8802d0a3e450c07c905d00de01c403691c5201e479c88382b728be06eca1f546d86160bf422f546b83de0252a34c80723e5519e003801328c3176c1d98168a823478c03591e70a0a019482e8069238a019c883900f23de013ca0882b523be450c1189461012951963fd91f4a8c724f44555461836207d40f791eb218e17bc0939444a82309a4282941128bf1414a2ec7af0ead516e18780c90a6e158c8f1802d099d516600380110dfe5162307c30f0c1d51668f78703061e478c307c5630191182e307860b0cfd515e9e68948a8ab0c2ca29c223281518a619282908c4f189c3398628a8a301dc9ba54438976018428285f92882510c0c2544f8e3e175c9ea530989864c22a26c1bb2285512e1e79434a893206440691df076647caa23c02b004e4012a22c4bd09e20604a21d42911f9510639885f909e150fe4a6943d811650ee49e8858a87307ac9e343fb8e8a01ac27e43f987f2114c1fd543780761fc29dcc267277150d61349430a867001c0d354318e56017c149542f898a13daa16c269024e06dc1e28293030a50ae454942992aa21da1e0c07109f50ef61e0844d0779509e34786b90da14d5e03b9356a84b054c34d85e6a847184427b54218e2a1d62a0fc03b011a0044064541d835a42dc0e7917a835b07340ec90bc835306b400981a8a837506ca0e9147057e45f2a0ec2c3059644f2a0dcf611eae0b047a8541984d6011414154178846107c57e5415a82a42f48bd81b721f15056a0a90b7038a42a2a0ac1d1037243caa09c12902c522e64ab88b8a82325244b088a511f20a4406c93f4a81f0b54196540d8e460a2a2e9c5d30cfd502e04f80c4848b114422586bb04895026a048b1504a62b3aa04c24d04c2300aa03c49f07e5501609481a6a42716449095403906a2b42909c0d90f16425a6edc5910b42166c6ed5073893a12ca5d2c0b51749403e394872b242509e6133803105de09e27f3c12902d13f967f2900f1fce042c8395401813e03a2924c09f01c91fc604f80c88fdb1fb437587f0a48f491c924879b24894c8e24e84b4a1e3082c991867e958f)) (q (ReplayFast.packedGroup 6 0x4dd48f348738052134403493750131134626888732979185633484490c2a24e2456c05f04d253c4a15943090e7517401444d1a3da477c2689107238a477c8f6805f013200a406d94fc8b7f058c26fc01901890fee15888f887c301ac06ec7412701036e262861107f502668f683e129f2477c2df8099220e532ca8991eb01b6474c04c81b129f2477ca7a91f523da201c06e85db23e503768f6880723e61f141d994bb086e059c38c84ad0d42209a06dc02923ce47b406e850f0a0a036c8f540dda20e479c8f683ad238a0ac4a5391f509be1bf4380870301ba47cc8f191eb0bc21f14a2487da89bf479c8f682b101321ca425e84df11ce22b4a3e817910e50eb601491ed29f2477c1d6946490ef1c6ca50484186f24c541bd470b893e4c5a30ac94511c913be1c58168813347b404c83e1902647aa1d6c06909ed026604c91ed29f2477ca7a91f5075a51a21eec8e711590eb601481f1007a176c1d987c528c2059ca5d8021003e120435086df0dc205b2150c2b5292104fe1ec845e81bb00a48f686fd0e061c2a04cd1ed1026479c01491ed23d6026428280dba8e6478a04cd51523d60a848e290c723da479c30a910728d200a40fa91ed0e52513c8f1803701b60ac48e98099079e23c48fa40998052513c8f18037024e07d413491ed0e5212f4a2191f5027e0f741f083ad052a229c45688a912c6239c4aa8841120221dc00284ef02fe026411780dd25ea41721d6c02903ea0c841d691f106524174494c06514f10eb68f68029289e478c093944323ea07d4755873f075a10dc2568928875b47b4093944323ea1cfc75583ad1253117c3b683210f2904fe8f68729228651c409f40db8052513c8f18037024e07d48f68729294e47d406d88f1a28604fc1e1947081b7529c8fa802903ea47b4a2791e30e061ca425e943515aa036c453875728be258c8f788f10e3251ec212883b15ad137e8f68729129e137a47cc26911f118568f585bfa3da24a401481f523da18542df492987ce51922dfc02900ce16fa47cc3250f4e4f82452d3df0ead21ce27888ff127a253427cc7bd0ead036e13491ed0e5212f4014894b1292258c4b0884110e6229447c800502fe0a5427780db064251e4032905c854354548f6802900d213dc8fa84f90052545403491e723da07d41508505012601048f142a1805254540fa806909ee47d413690c723da479c3948eab0fee47cca2791e30542441c09385f9288a510c1e1829b086610d423783a30936117c8a1834129990a868f6802900d213dc8fa87f723e607d413691e71d560f8c14d82a1086610d43a1846f0746126c8f8845f068241742bc8b310fc22c2a2dfc1ab001602322dcc0a701d1134640c91ea899f00dc25e894b1292258c4b088f111f2133c26884f109de16fc2dc86ad0a5a19a449485fe94f3023447ec00901d113f6a2b875689bf53ec3ab4029a3da3dc426f82cb23be00a402b950723cd00a67b891ed09be0adc8e2802928ea474c13680770e92529414f4029a3da3dc426f82b7238a09b416591df28ea474c27e8f71289a47b48f38729097a3dc428980290bd613c447d896311e229e47b891ed09be479c39484bd0a2600a42f584f111fa255443b82b7238a51d48e994a30bd609b419c829b078653840c34a79a3da3dc426f82b7296a471227ed10707c601cc14d833929b500a6014947523a647b47b884df056e4714039826d0596477c1f194a5053500a67b891ed09be0adc8e294d9220e47b47b884df056e471416591df09ee47d401484f9900247aa014cf71289a00a2069c26d05420a7c1ec833680533dc48f684df0596477c01490c703e6479c28982b7238a13dc8fa85f9163500a68f68f7109be0adc8e294d91ee206d4093802923da479c2898729097a137c15b91c504da0b2c8ef947523a613dc8fa94410bf223ec47e944512c625544208877030a0f0c150829b0e860ce48f8905d0af229e406944f784da522226fcf7123da000428f85130a4e478c8f391eb0986137c027805500a647148838749270d137e7b891ed0002147c8f184c30a4e47ac28991e709f2176402584df0dbe1c7c8f984f70c22540227ccf7123da000428f91e30a4e47ac28991e709f2184c261950c89f33dc486391ed0002149c8f5851323ce441c09381b509f217ac30891f509fa061443b8955115250d4a2891c489f347b47b880010a4e47ac28991e70a3e478c27c807128de41748f98701200913e68f68f710002144c8f3851f23c6130c27c500f8e8a508a802d00f01e21c6ca509004923b259448e4883910612a2000c001297b544c8f5549b897a543a098d3bb0cfe04c42da45df867250022e9c5df0ba513f61e183cf29a64712000d1ed09fa542400044fd80023dc4a8a950709f9511e1348329052113f600084fd220e03b4a7b48598976134227ec85923ea3dc4a8a84fd23da1fdc8f9944d0116511c01486eb0dbe52ec86348599ee213f40008745289a511a27ec001098a47b442c893d1156526c8e282690e56512c148943523ea0f0c3a294f323e20ca482e807109f9526e0009363898a01dc9b154598f461d5aa23c001098a51d48e98f7123da022c0168029288e478c86385d910fa13f42b19459201d0a4e1348292a92309a439594bc800347b4a4880010c2b1854a324001a3da51948838f7123ce015ca8a91ed0e52) (ReplayFast.packedGroup 6 0x4894153927f03ea4b4c2819389256521ae160851b24fe07d496940af80ca02bc422d4e9253d02be0579427004a00fc01e803b23fe43ac816870f0bbb0254a2e81b103d649fc8db9137071e084c093884504f50516437889e815f0194969944521d6512496c88f9244a53a494f80370b7a509c01f803b23fe40b43878095036202bc93f838f04f6227c4379441028902be38785bd006e12ec1348873226e46dc093805f028221ac2ee886f000a228447993c9015e134aa24c81325a551160329443807a0242a20c213236d50d62ed8168a863513ca15c80f25bd509e0328090a847054423c869f25c1504603294c0a81b00e4382875712964d649c793cf279214dc16f9436a7f31e8c96e44ef8072216413d85b709dd4fd608091b68adb1cac15b82908acf159c337856ca2ff1cd403183250ade45fa9efc73500c64c14a548290a72312841fb538b8e52252c4a49359279a4efc2c593f282ff049c0db817e80c30184a4d5325885212ba988c381076d47d616d86faa3df08c42fc8c12a3c7473440191dca28b20548e6478f864e1e3a8a0c5e109c144fe39f91eea1db1cdca4250658ce6179282fc73726ed416e3498820a0b30f6c0d55057893612ca819c74126cd40be02d91e29fc705e427846c386460a42150c2a101290e4e020871509b90a86361905f27464e2c1c98fe30076452c81990530052416c0f8902f03ea415c150876120c10a8639a8061056a0a844079063114e4c1483293591292513c82c8037265a16249df505f8d864e8c1c98fe327161d8401d914b005207d482f80290ae243b4080913d228e44e41e282b5262143b68768028a16311cc970505f820245026e7c49d047d1b0e9d190b120b64e2c819905f0bde0e4c014903d0d861b5c6e750b1a7460e4c9c5802921da04048a293df2281418e1e29310877b16f49c3439380520e4c9d19391020244fc280914087273f8c01d8029216247d4992905b0e2a1424a64905f0c9e07c40fa944f205e415c83283bd07264c5c83193f8a62f1c549e051f580d64e7c98b51f399fe05f4671514b80d20242858d3a3216207c48f950b1a7463f8c01d802927ea07d4a2783bd23ea1c54a64864f02024504858913d229615c41c993f98b3a3502876c10121d947d601493a323ea040401453f5a74647ce014810123e52e765ce91e1237e0ac48e653e78d3e089a9f0c6750da14f7e2b885ef1b814ee635d8240a75b049c017809b09fd4e9e2f09308a74701ac9c1539d80d64e7a98bd061262e07d4a279057101e419299ac49f26692f8e206841917c53f8e7f18028a723416c2809058a71700a48f8803b1fc73f8c81e80f71fdd4e1e9968703006e252c9ac8858a6c31ca49f9533780b60c8c3958290a65b1c0c3ab5325a0c2142c82d5317a0be148483053119ee24ba6a3190c6a2ff45fc7b852e78e3613728fad1470a1645028f9d1450a1245028f8c0670121478e8f18735064645fa8f7d33f0fd147b699e93c0a3d71aec97c51e78d2a089a7f1c101021a3f8a831c5710ade418a8bfc90107ba0a425cecb9d23ae0ab48e44b9d856a0b1c8de496986761d0c14f496584962e7240fc719103d04c6990813092c30184a22495f84124c424abc46d25cd0fee39583fa928b1cb4a084141839605023b1c76322fd02662618098927b00ec046493b80ca023249cc1f328c121b602a886c926f018ca53493380c6535a476c12b27f101f6133807c835b074c0d6421d840a0872119c207046508e6103823884fb099c13e427b84ce09ea10fc205043d088610282208433081410c421b840a086a269c4bb09a508ee103823a846f081c11b4235840e08d214ac269052913c625e84f0852309a414848e789464c92416c81d105913b625e84ec89e712f427948db91da236a44bc8ed112d222e476888a90d323b443448e3928a238a423c8e7108d216e473885a91ff24f447f409d92ae0272487c957121d241e4ab89069163255c458486592ae2192465c95f119522be4af88ae91c32594470483f92ca20fa485c965121523964b488e491a325a4468400592c20012334c93b0cd124c649b866891cb24c433448e3927219a2470c9330cd11126472844891bf2384224485d91c6112241fc8df0891027642e809c800b20fc0024847908e00128f1c73500c615c49f951df8412531a8e9c741285d471602e94dca28707cca3351078c96509a863c06328f90f0626283c0a0bb09aca0642798e1209e2802c4c927cd3dc603193f4819f082c0674eab8d6a4cda735c2c1277121f6261887c8547126c1514b0b80ea4e7203fc4c300fd29e603a93ac92c7082497442dd84de0b7214fc26d053d0a76136829c8a6b131c29a422584120892113c209044d08b6104822c851709ac145428984d60a22142c26b05090a1e1358286853709b414d44db8986136a270c4c309c10e2613883888b6b13242da428384d60a0a120c20b0481091e1058246847f082c11f44dd8986137226cc4c309b1255603993a6929f09bca2d48f980de52ba478c07726c118862619390875b1a7499640998ab61372014c02923ce026403183ad2389187e2d6862089a3062401140298052134403384c50c3e4e2c8f5487383d239aa30fc4d123da2064400880d23be47d48f9861f27450c7e034826d06720a7a18cc319089e0c7a268c87300521344034910700c2))) (q (q (ReplayFast.packedGroup 6 0x2bc7ee809f00e2008c09293fb045e4e9c9fc808b10aa4c14a5f8ef90bd606640c09136a7f302bc7ee805300aa44dc912819926c94e9e05794a51fb93bd626792b328f63bd48524ef980e202bc7ee80e926ce0c843a493a69deb0114262826b00e2027c011812b015e3f7477b93fb01d2128c8db811124b25154a5c4311815e3f7402880450ec24b6496e8855260a0c4491283290ad9216e0578fdd005600b48ff929f0e460264a2044cf815e3f7402b92dd0ec24b64393830b1dea3be442d8025008e010c94f90eb0e064fe43ab9387129a16f4a1d84cf036a022a9fcc76127f24b629d3c56d2449216e0578fdd10b651e2188c76125b23bdc183828706221c84a15927e90b702bc7ee91b729524b14a7992dd015e3f7402b876125b21c9c8db885b27e615dc2ba84f129524b14055830b1dea3be49d390eb038e022c42b9359271e536494f855b27fe1fc416f847d00fa4b848ff869b0e4613829d3d2dd0ec24b6439380af1fba015c8db885b09e24fcc2bb8575295202ac1858ef51df253d49d3929f29b24d644a587a32659536638194d8a9eb4b740578fdd00ae1d8496c8727236e216c9f985770aea13c4a5492df29ea203496954f58ec24b6496f8701258a02ac77a8ef929ea252c9ac94d9253e156ca7bc5d910f953d63b092d925be1c0496e87270616516242dd4a9258a02bc7ee805725ba1d8496c87270616240447f885b129a53d404581d30376071c0ea927f226e43ac969812912724b7c3809458a9eb02bc7ee94f3805600b48ff929f29e31c8c04c44fd8e4e1e942b784fca9c31c3c9e793c90a6e0b7c3f854dd8e2a0262a6dc04b274d02660238098a9b321649e786890b56535e2a394cd921e24c2314c72f0c51532e38b94c7875e0a22a61c0772711528e1c894a2a97b01d49c454b58e1e4f3aa57c73b0781528e386827aa05b528c816414587020fda0a1c145028552a605781131fb9529e3498826a8834b140578fdd022646da44fc715253d0c2e0578fdd1dee227c003944125b2528c816804523fe0aa415d82bf244a496493f873d01a612b4185837aa94b071c8db54a3815e3f7408291b6a9431cec3af5441800e00240578fdd056e0b24161922524b247fc022902d015e3f7407890a5067203a244fd441113e40b2a4dc3a901a61b7c1448287073e0bec19b845f07be0a6a1d4c30507520a0aa48c749053d227e0578fdd1dee03c4852889f25b20adc16582c90586489493f925923fe01bc19c829b053e0f641ef86df05120a1c1d4948985f6117a44fc0af1fba3bdc44f925911f2489415482b323fe49fc38b8289050e0c1417d839f08be0cf42558378913f02bc7ee8ef7055e0aec91291ff00de227aa20c0af1fba51048ff82a9244a0aec92c82c329124b62a3cd4792149522647c947da14a51ee0578fdd28f303e48db5441815e3f74a3d927f28f2489415b82af288151ee0578fdd058a0b2ca20d25925b20c1ca205479815e3f7477b831124b20b2496c8717296d0c461888307050e506436f86e1073e034c19b8011053a0b741ef845e86230ea418844f9929213e2a3ac501205d51ce01f828689fb13f49f9547180ca027c9ef546980620b9c9e45467806e0e3c13d546580be0f1414954638c264e8aa30c7210511517e39e930aa8b70e0424f83f6a8af19ac312544d8dbe4e02a24c6df050d511623b9330a8831c5c1435431a71e252c3ab46d18ce61b42479c0390e1e23cc1c788f7109209ea479c5bd10b10c461888282815f02bc47990a4815f02bca08902c92c317bc28484f092b71c3c9e4934f10b102be0579259021646da479c0af24b203fc8db489f8e7a1c5c437d495053e0a243858286908f1c8c144414188aa0c6a057c141205a02bc44f90a482830504912884580d253022eec723050d05fe18382868283050403380af12b642920a0c84725b244dc422814121d6177496981b9024e05fc05790a50e6a17bc4b08231236d211ea2485dd82fe0a3405790a528ba49fc04a81eb236e44dc1fc8231078a2fc411f84a31ad20364670417f812a21bc8ff85dd253e1c3c423945d24fe0a9c0a090eb006e0e3c13d8899297e02bc852805b03d646dc89b8231078a05fa437c14121d6177494f80370976211ca2e927f015e429402d8269007e0244a1c806b226e46dc9598127078a08c4282817f25b221d438b84ff050e026c183902c8bbb21bc96280af214a17748ff86210ab623ca2eec14121d621bc962884728ba49fca2792df008200d438682a728624b6438a85dd013240b2423d2d3108e4b64287851b25664a7c9fac06b29d1211e96980af214a211c94f8503256601ac4adc091007623ce816889f81e646da423c86f258a02bc852805b04d2050487580410e2a53a404c93c10eba01ac033902d25ba1c949599137013600bc25e8579024e17bc423890109e521be05793f5214905060a092d303e20252435c0690119050601e8141226e019ca684141a36e05bc316803d015e42941188141258a21ac95986270bde452c04a922503de49fc1fc83c517e64ee42d4486b807a01ac0484845a9d64aca0a0c0af02024292057c065108a02bc03280950122009401f803d007647fc875902d0e1e21ac0a0927f05820a9c96c88f9244905060fa887325a644dc8db85bd0282256c42c486b80ca02bc048803f23fe025443592d911f2) (ReplayFast.packedGroup 6 0xf4c4b295232a91237e3c692ff10590f4ea87950912ca31cc114869527564b840a88d3307a612acac443d3aa12543caa4896518e61a549708d3308520ffc0a881330452081c65d8c751b96376469a8d6f103a125c35b84690f9e55ec3f0837f118e232c46f896711a20b4c16a882d07a633e43c2828d09360d22699c0970d2a4b840a88133275602ac1148353197631d46e58d3508d21f3c13a957b119a22e4aad882699731d1c14e4c739baa20c46ec4965aa125524a87933912ca11cc1148255197237241b48db90d424b8409981511a6631cc65c558f89360dd2639cc7304ea11a43e7957b119a561c45c955b8ede0be26dcc0ab016a4d4c6dc5339aa1e5424ac1882f26722e8423982290d2a4eac9708dcd015604cc0a88d3708d24b746b8837f080e1f3c1cd95872b1223343b7849b1172556c67d558d88ea4b72ac5c47325b95626ac384b32ae207cc2ae86d6ab0f11d441355858cda1892ac1c82f197955ce35b84970fca55caac0c46f085612caabfc06f053555f63e68824aaf711a413a8419073955e638e8286aaef037c462c32d118a15faab8c825104e489638c92250f055426aa49571049a5422abac46f096555ce0be92ef905a4bbc11d5571963e0934aa4556f91860cb2ab6c073053555ae234837f080609d41cb955505f155a638e828491872254461556788de4b72a2cc68f28b155962238398aac711cc259422191762224110556185f2557eaaa839caabb18fc2e3555b85aa0d6c17b55598902209aaabc4810451555646588b6aaa714b42a355518d721b52aa7c719291555362ed8654aa970a5ca03532589324c92a87d50f2a933034aa3c82f181555162158096aa1f543c1299543aa5a364a2b4c6750ad1550638d94c890a32144491553f8d262092a9ec52d0a8154ee34a896325c2010c05c8147004554e624786b102fa1f8c11d953787aa54d646a8890aa671c7c26e55318e860a72a97c2a9240954b64178d94aa57222c4915521862a545638e8288aa1f5454a8784712a561a4c96e95292a42193499c8d7119f637646e987ed17420d840be87e325c2544c0f39116aa5709546eb496584aa2592a89d3470d42544aa8ac82f2a2954a62388371297d54962d68622aa2b5454a925527851e0f4aa92c2551ba95456a8a882f2a47092c5cf4d6b8fc235aaa90c693104e1e04a88551f8d721934369551d8a5a15fa9f0d3e10ad1546e0378022aa2b543ca8a869508e24b84975809703e65442a8ac69508e24eaca89c30f104d54462d286d6aa1f0934a86cb1f2a1320bc59055078fc20f52a80d3790afd53f635d930ca9f71cfc3f449198e8a50ba2fac0df0d6a20743c6857f122a246442688e1112e25b411d85f5105953e63b78546a9eb4eec3ed54f38d6a05f4272937b0475245e48b857aa99b04dc10e54cb8cc6151a48bc9171059057e0af92e091c7238c4b754bf893612d2a5cc639255952a634a90b0a94b1794a3ec6730da5516635c9458a8f753342a05479827a0882a2cc64b0da523164628918a8ab243c44354538e8a13eaa24c7210509510684d91a5046244aaa1ac5350cfd50ae433887aa5db126421292eca7f3012414153dd909a15f29d5c69526a14e9e3aa8dc4a5f71a5411552df80ea4e0a96ec499085212ca96cc0b501aa0d6411c93ab25a72194449485d893e04fc1a8452f80aa144439a808b27ba13c2172c70f28d10b8615c946882f704a40f380432869027613384bd10ae21549c79305279a4f2486393f309e20b9417083cd079605ec42e84ff0a5e027245fc06f117d4b1603692faa5671cd41484fdd8fb60e04a8d48bf868a03a203dc07b01150c2e39580550ada0c2c149475d917e0cb2185c37f091a0cb4460885c830301c4a0040af861602bc63a882f18ed02bea3e8181015e3f7494f92b30a261d7496c529f80e203723aec1810e6e1d7293fc84d126149661c5827aa44b1bc43ed51ff91ba22cc17b4561808e158426e51b7808a0a1a2efc7230bbd226e44d827aa26f0124a6544ef8e1e13ba875c6bd25f142960038288a05b1c4c9e04ef98f920e2277bc0490e420ed41444ef5924e17ea735c04709b5254e3de932c913f1c14a34485b8e460134270476d85f61db416e475d815e3f74283889f0eb91e3e37886e10fb51b6e1d882888bbf0134a644181830240b2267c54b0aae0c4630686070cfd06063b092d9061602bc7ee81810a4a144c293851f258a4acc969929f008e156c04c862109b61bf436f871f23fe16dc2ec8a7925be00ac8759137072a06d40938143828609ea0c0c0af1fba133c959831100a6015489b922526ae133c95980af1fba0c4402a92250e9201448528053226e013c3b092d9030247fc382885b25ba1c9c1858ef724fe177c92c87a729a60a7c3ab849f07d20d044a5845f271e01f473582df21d6010ca2945df815e3f741888051214a0154912804f0bbd0c46188876125b206048ff870510b64b74393830b015e3f74045943b129a5162188c4cf256602bc7ee91b703aa06ec9698b0b226d060642d84cf25660c2c0578fdd008a3bd48758181214a0144188808b2a2206d496980fb226e496453c830728910c460c090a525ba1d8496c872706162154a1d831112a6253492c87a7265a1d5c94f86db0dfa1e3c04c85732589060677a90eb008a09ac42d84cf256613143b092d90616)) (q (ReplayFast.packedGroup 6 0x2540f481f50cee19ec73a8e790e2257e49ce4e799cba39d42629605012a07d41058e7b1d5a3adc73c94c126920f4c28d8e479c8e03cc72f4eb79cba53a2756d63f1d5939e6b1b8eb49ceb39749a48761012a39ec0f486770cf607d43118e5d041a083c1058e7507a638dc5df9399054258e4b1f85092c75397604a81e903ea082c032806900d6397473d8e7907a539eeb00963d2c8e39f273cc09503ea07a4032806900d6397400381ef0ce219ecb088e372c82550425b85e69ceb082c73f8ebd1d6e3aec28783d29cbb19dc33d862308ba115c22d820b0e22417c9a0835107fa39bc72e8e7f1d82394475b8ebf1ccb15e48f74e5d9cba39647748ee71dc60ca41e785f119c9397633b867d0ce219ec1058e5d1df63a549ca83cf0bf208c45f94e5d841639c472e8e650bde0f3c6728d790f1a3622738c3290af247cc5ec4e6f8cee117422b83510cf6188c73a8e4b1cde39c473c8e7b0bda0ca4ae35607ac0e3b92b23c03f2af159166f488311bd9590e3888782ac835904b1d963d0202397c1558e50ac8300a472781011cf958fe77882ab1d7558f673f82ab1d2558ee75c82ab1dd9583633b816f0cf618ac22b845d068e3b247298ec71d623b34769960d065217e467f56399dca0aac75456379d4e0aac76e5579861255e2b1ac06d26911b6e39086da82871c341ca8142ac671c7caf15307a60e4f22b18c0470ab64ff2b17c45d08a2082410780c70196011418b562d8a0e4fcab15c043018958a62eb87daac4f0834107826d00ee008ab12c33f01d5586619c9618ac0b0834107960487c70f8c14d56238c9a50bab10d4ad2701587e35b8238ac3b001c077561b8dfe0adc3ab5619841e082c03780eeac2f3b2477786291d715856764856f1d8d584e3c69572ac232efc035809503ea38dab07ce5f0a163962b06c5730ae23b9aa48c077292123ae47584a8ac033a0c74982b11cfd50fe1068209287d57fe713850b2bde57547144c39878a30e2ae9c53911c9573eaf78e2cab9308c470d55c78af233fa721c8151c4539060e185ef0a5d38f67208b571c8638f408280f31c4201947294e438222042c07f8e1300ca38d2720cb571d0638e407a81071c9a019470d4b57ab725724aff8bbf16ad0b9601c870f2c1a0b9271dd3491c9938de71d8e370a0a146c7714e3b9dae3b742878eda9c6f583c7724bbf8e360104ae94b57ab92573cb09803f2b8e2d5c0858e3a96af5724b09845108ba00fc18a96152b8e2d5c01e95cf177e0b9c71b4bbfab8e5854228845d2b92584c01f83152c22573c104820b2c0239041e985051c8603749be80ff1c692d5e104820b177e092c5ab560185ce5802ae3d61508a21174ae49613007e0c543b095cf2c2e38e474582e7185a571c06e937d01ea3932b0bc03f1cf95856ae49613007e5844ae782bd1c7639f408595ceac270244ae456118ec2391cae7934901ea397ab07c5031de158369a793ceac17227ca18c7052861582628585171dad580e106820f0986010401155ffac06573c9a495ff020638d2affd5ff2c05581e2808edcab77117422b95baac0b09ac01f8022ac073914ae7810b1d1d58061098b56abff043cae755fda6924e52afdc3d31d1557e69a08624abef08341048049075e07cc0b155bb869256eaa84c0492a1157d61e98e92abe74d241a355f184165782af3c0dd2bde147c28995e6abdf389c2828e24abdb57b428f85251db157b671485171c4957ae3fd8e32a6fb117422b820f041603bc9be83c0abd301440298e5d14f2392aaf3c0dd1dad576e38d95daabcb1564af1c5d709b15726ae493492b9e03ec0838e34abc30f4c70d55c9ab9e572470955dfa6923852aeec06307f5227e15e889eabb71564a4555d980ae13c29f4c76727d1573e71e8e832692573aaebc7030e0a3b140268ea0abab1c6cae9c55909b9574602b82bf03b2022a4cfc9eb0162267aa56c20d041e52b2ae7c0f31ca55736106845708b6082c0d381af03da0fd203dc07b04f12d8e5b180b31965572e9a48e48ab934d2407a8e14ab8f3a342828e92ab8b4d2472f407b914250ec03d55c19cb2570475b55c3841e082cae0c34501dd56feadf804d00823872adfce25007e3a9a736c20d041606c40e681b51d4a39b41f181a4ab7b17ac1e194b180a606d4a5855bb841e082c07755b988a219c441355b7ab6e0a9415d8e1eab6f3a7c1578e1cab6b0af4ad9d43100f956c60bb8234a7671a6423d93b2ab5f0ec414255ad816e087aad5c687299956a69a3804325fd067e0cc819f004554261da9508ab4f1a14aa955a58fa61f5c37d55a386c6020c09155a189421af40d08242ab3f1bac36f87daab3b1a1c12f955aab3712840c6823eab331af40c78240ab2f1f7c27285fb2b2b15f4426892aab271af40c78242ab2312840ce823eab131c7ca6d94c9087b02fc11642f98cf219d431242f585f210f417a555b88da02c410f5559a51e3f0428392a2aa731da429a54e38b5618cc2e352ff8d42538a1abc46506ae4bfaa91c6a1090220928e5cf7723f60adc8e5550f8d425562a84c72105150d3e350931286970d3c22a834aa3bf054c8ef52ff85aa0bda1e9c3d325fe550a99cc6950da94bfe12995489bab1a549894dc9907637626dcc0ab2ad531ce2408c73268d34ce4178d9298e7157425c49678f1a0cb21e9c47507a525961bf953887a7) (q (ReplayFast.packedGroup 6 0x14476281cd0a0e523c76341cd80a207347638001053f523cadc41cd800e2d5c02180511cce011475080471d8a0094adc8001063e015c0e68ec3053e417c7588ecd2b762514729429f89ee3b3a028c0070002117422b80510e7a3844725834d053d073610181cd287a2282725c0071c932d5c10593fa9c230004028873d0aef4ddcadc405180a256e4000905f000e56ec07d8e5080a30144adc8001063e15dc424905f051a001cadd80fb1cb2396c8bf8e609093001c2ba8b568aef001c5ab80470aea15dc28385191dc115de76b850d1db115d62ae85a484071c3ca334051800e4e24000c0792b7238f400088771dc60144289851f2bda3b5c70780072bce4df47244051800238f4adc88771dc63b7428c8eed1cf6001c101400180020144765420381f65712028c1111d25000671e8079063e56e4104820f04060144012802d00560002028c20300a238f42ba8577109238442bb84c52c4e570c0238e4a909338f402882030aea15dc26288492c4e011c72a48499c7a080c2ba85772b7208341078e55273223dc0148eef1d923ae438288489cab4d24725cec51c9303ec72b48f78e3602622bbd5b923e6001c9fe45758406014471e95b90aea001c0388e7b11ed15d62ba80510aee3846adc8c3d88ba115caf98eae8aef15d43818051063e117422b83490aee3ac4766937d1da630f2707ce7b2b7115de9a480fb1ca215dc424c05507f515d602884c51c7a01dcb138043109203ec2ba95ca909301dc9a48e5301f23a0a2bace0f098a589c022874900ee1c0c18f80fb0aee212439387a7129625349c3938f287616f42ba808b269257a2707c07701b923de76480fb1cb521269a485772a06394a2bbc67d0cee19c433d95fc8aeb39b409d827a8407080c003811501fa4db2101c2031c7a15d4adc8209041e04540628849269e383a2bad3fd1c79080e71e95b9005a00ac43b8eb31d4d014671e95b9041615d41018051004a00b401585770ac657ea2bbc209041e033418988771d4d00068f980cd06260004aea8ea680a301e418f95b90412083c0288115018e39ec0628e1105be0c4c47b85770001384629b8ee923e50146adc831f000e010c7248e110a6e01449ac8ee9022a47ca724c0450086001c18f82df00a24e3c03e81111cf90146028820d0416215c47d808b01f604440d88e8d0e5213c42f59349034e39240da8e4a80a3083c105805700aa0144ae04e118412032a101c2031d8d383e29b855d0ac63b249df8ec490930c7cadc82df062601f4750420380ae56e4104820f23de0c7cadc8209041e080c0638e7b018a14dc2b18ec905be0c4c76293bf1d4223dc2bbc84900f9080e3948e1101560c7c1018209008e0114aeb8ec51d4215dc06582df00fa226445093cd11ea4fcc27893cf0a5a1ab42c594d88aef011c76295d70e520c7cadc85370aba4f3c76488ef27164f34996859127e515d671e95b91c1e3b1c76680570aee00942ba45779d9a39ecb0a8e551d9115d63948e1101560c7cadc82030412011c02295d71d8a3a8427e8ec90aba032c16f807d113222849e688f527e613c42bb857529b1383eadc867d0cee19c433d80fb022a3aa470793951dde3bec73d4e0f8e520c7cadc82090f4e383c8f993fd01960094023804505be3a9c38295b29c1f1ca402b80ab063e080c105802d2a061c0c4a5894926b24f349e793f309e214dc2bb857527fa536400393fb1c1d3aa618f95b904123b9c770855d1cf658c40658025008a3b5c16f8ea92a064e4c03e51f38aba158c76c51ef804a00b40158ec51d42158c18980cc9df7001c9a44ee98e064f3a436c73510d93b8e765851f1d893b4e1948e529d5f1d9c3a087949d5b1564310431fab723ab4769831f1dc63abc76582c31d413abe16482bb1d5d0c7e769831f1c7a38847168eb3057a3872769ced31dc738f4759c0451d653b4e18f8e791dc53b3e769945f0fea3b3a771d5b71d623a841548e209d830124abc4ebb809a55e2756cbe32b713a96b0c8e149d3f384c0798e1a9d2f0c3c2ae80ca9d23084c70d4e779b3a20cc6fe4e75906237f272ec04b287d39563d28dc49c8f39547238e2c97c70c7c5f18e1b17c6397438e83091cea1d84ad78e93100e3a5a73ac7611d0e0b2c7494e5d97c61d8473e82c31d2538d607c81051c69395672a8ebd05523aba72ac2b705863a7a723ce1f055638725f1c20b07a6021c5f14e3f9dca141c76e4be384160f4c18f87610eaa38b218fc45108ae116c1058e5d1cea3a44b238e3f07a63a940348e791d5a53541db831f0e8e025472a81eb07ee2f8c3aa8e5f046239da18fce911d4a01a473a820b07a639e418f94c10eaa391a75bd6071dd93ab613680692c064dd471b4ea59c7e3a44b238e5d1d4a1d847564e55841e082c19c80e49c7f3974107820b1c7e4bd472a4e3f9cea39747488209041e03cc71f803b061e0312748ce751cba3a440328eb71d8603fc72a4eb79d2201a403280071cea3adc71e810101fe39ec7644eb79ca20ab47294eb38e3a0c4c1434e91a9822d5a73ace911cea39e473f4e759cba3a1c15682a71ce93ab675782a71d793a9675282c1056a3a7a752cea505563aca748ce5d1d0e3a4c16082c71ceb39f4b238e829cbb19dc33d820b012a07d40f48e5d1cea09b427b96030c4a39e49b28e3707a63a4273dc55d27f939e639e948c9ceb) (ReplayFast.packedGroup 6 0x4184871d08a2116c76083bb05091de6adc800106121c74af881cd005e573c7168e250a3638ac53c8e190aee38bc393831f08ae116ca848e170ef24d9c2f586112b5e388c1fb942d29a6387a3bfc1cd0ff638b23bcd5f1039a00bcae78e2d1c4a146c7158a791c320f0470a85771c5e117422b845b000e01dc36d8e1f06a2388c1f98329078a1d3c674402fabe2073471695b9041a083c01787050e02387471893991d5a51bc71485211c5500beaf881cd1c5a00bc71887791c52142c2908e271c5651bc9c04779abe256e40178e310e36073471685592bc6137471580070a1e4e04713402fabe256e443b8e1309960734716845108b61f3401795bf0096013470b8759877e0e543a782091d222dfa398d3670fee2122017d5f12b7221dc70984c3039a38b42bb8e2f0e4e000418f95ff2a82575471485210f4a38ac2ec8e17005e3aec70b96271c3e1f34106845108b6083c70e83bf072a28b413d80231132013c03893050e611cde3d287270eae25249828007009e13f4713962700e2387c398d4471c2916f60e68e2d00020c7cadc8309053e50c470e43bd8ab20ef22ddc6132b9913de4528290877b389429b855d1dd200cc709429f839a38b4000831f2b720b7c18783091c263874018807c839b073482f95b8839b073439c948d2b7107361de8e2f039a387c14f8e270cee115c22d867b041e082c71984f701ce01b470c83fd0c560f3c2fc8d870f0e362227bc1cd053e58d47198e1f1c4e19dc22b845b0cf638641fe862b079e17e46bc43bd9c5e0a7c71381cd1c3e1cd403195b90e220c7c22e84571c2a0d441948579256622ac47f84f30eb21ce471987df1a09073673c95b880a357245eb4001800207340288e291c4213dc0818e1480a313dc0288001039a38ac71e831f2b72117410484570aba1cdc1de8347069a16ec71687311c4e1314b1388f7004a010c0228e252bce385c70e80cb0b7a0b7c4ad4731800207342dd8e2d00a238ac28795f08b7756e427b845d08ae0ef41a687370002073471e855d00a238ac18f8eb329ba4e24a6f8e1d1c4a389c16f80390a06256c2dd902d1c610ef639b8731274a1cc400081cd09ee38540288e2b1c4238f418f95b91c5a1de471783270f4e1c9c3bf8e27098a589c47b80431c4a385c28d83bc8eff143c2bc8cf68ef31cc4adc874329091cc639b8001039a13dc70a80511c56388418f95b91c3e0c8c02d87791c4e4acc45588ff0efe38b428789450e6238bca8b8e328eff00040e695b900a238ac39b84f71c2a387c02d87791c4e38f418f94dd1c4a140c4a290ed1c5d1de670f8e3d1c4223dc61e8e251c5e1de4a478e2c8ef31c0c28d83fa8e6f38f4adc80071cf513de71e95b91c92001c73d8001039a39240388e2700a238ac0368e1900de387c39a86770cf6188c0278e21063e38a4284917f12c224dc71789011c660f7439f90c707864e344048e30839b38f472b80512b72082433b867b041e39ec0628e4b10ee0b7c3bc94ad009e01ac034806500ce188c15081cd1c6e1cdc39c8e4f2c1a39ba0e6c20f0412031416f93fd0a6e56e4725831f09ee07347284779ab72395c43b877f0ef202420e6c70f03991de672b93fd2b72083c10480c50ef20b7c7258e7b00a2013c035806900ca38dc72a8e4f09ed1dfeadc8e5727fa083c10480c50efe1d62028ca6100a201ac72b962094c329840008e3d2b7221dc7108051291e38b4af68e7b1c36001c06e937d01fe3852530c0012be121263088e3280a30004adc820b00a2212471e88772bde5782424c0512b72082c72b8e0f10922d5c43b8c0707a63a347478a610ae238ea530c20d041e29845328022980f582477085051db12126707805100ca301c4248ee102063962424c0511c1e01941058e451cb6142c4244e45863e01447078c0700d2019c0278e572b7208241078e451c7a040c43b80c5018e392c76c82df0a6e00a438181cc9c8b12f418f95b90a0a142c76c8eb91ce61c6c9ea887704d24cdc2ec8e45114e4eb47344c0788ae01a422e8065068e082c7638ec91ca6142c2b88cf701aa301a707ce571c1d21261e98e4c80a3212400095b91c5a395c02888491dca00047168ecb063e56e47768e6100ca397c081960e9cc3082c5ab88771d6e57d272fc06900ca3af48178e5e9caf001c01d8b569ca33b5c76c8eb5205e395a0e6c039039913de7508ec5007213da424d5b90e2252dcadc8711278238f442480070412083c72882df01893946adc8849000e0c7c00087111cce013c7308e7b10ee0194727c31f1ca256e4104820f018a0c4c7274e518cfa19dc338867b1d7e3b7c7778ee728ea4e52727ce4f1cfa39b444c93050c52585c0818e509cfb3b640818e569c9f00a40818e4e9cc3000418f95b90412083c71e8e2f1c3e21dc3148e251cc2229c2ae938f019a0b7c1898e1d1cdb00e438793c890930c7c00095b90e22399c5ab88771cda00ec4248e609cdb56e43888e6c9ccf117422b83491c423ac47338b57007639b6a5687589ccf3b1c76680651ca615e41948c3e9cc3389c7148e2f1c4a387c280917e9c1f383c71e4e5588ba115c9e14e4b8412083c18980c49c2301bc9fd4001ab7238f40008209041e031c3c080c489ef0c7cadc8209041e031c062853705be0c4c750870f039b4f3c9a793c880a339ec71e4001800256e40038b57008e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b40fc505983da090a81fc4891ccd40b616c845ea01f23a49788e671bf53c7613883828ad319ac2b443cb840e4bc445e83cb11b9394e35b8e5289a3062c2684ec59d8a344275ac0c31d693bee99488929ddf213c45d4ee78b1a13942be4ee581d64102771c20123e207ea770c0870eaa0b4276fc49304710f5e195844707ad3afe0718ebe887b056c21e4e5b81aa124c72d4ed9a08655fc8a84ed79172221a769c0eb182a410a767c65310324122766c42108162c32765c41f08422b72764c01d01cd3b1e0cf82429d8b03546114ec382f2077222ec459089e11747584ec18b22048275fc0e100453af612190f103553ae61dc83bb00920a1a72ccdf91cb2308a1c1c38300453ade75584932add0f2e19583cb04653ad634f822c9d634ccc8fa845e9af735ec06c8ce69d5b08ac97080430fe13aa66778c6906ba41046348cef1ac255fc147835d229d3a9e06b90469d4b40f482582c305563c5c734903e9d234ed47f9916701ee4102746c1091fe5394e06a82389bbf2ec43a68dde8fdf1b8c36f87ee9a03394c1df4c15982a340406b8bdc982b035406c8c149d074bcc2544e7d88ee0e7ca444e7b808e138273cc019035539ce1b5835f188539be2ae85a69cd301a414d42dd814a0b72733c0d70d6a08e2730c36f06ce333272fc58b2aa5396e35882389cb3035c11c4e578942117a0bfc04502fd057e23c815e9cab05f435882369ca7116418e4e5186320c7416b83789c9f0e049c84e4b88f24b82724c0b52b45391624794f29c87124c96c4c398d3a30e2027c50b009d38ee395961a9c6f1444ae8407b806201ea71ac6832ab927e638f89f880b31c3402c4e3180ae58b2717c5872b4d389e12d95aa9c471ac4ad8416182c257ba710c47f2a25387e23594cc8d8704bc82c460f808e183a02dc05b0d8538762368bd69c3300e4a5a4e1780c64aca0afc69b02bd384e15893369c1f13148074dbf893a47aa473c20b11cd338e239822885171c7414545bd874e16f22ddc71f0b75177602685dc989f11d4a534c3d809a417261cc5590a964f944134c2f893a564a603d56505e12f5e34695ac97331aec32786d296b7188443b831494f308acad480c882bb05741164a6188f605643ec83ba945b11941b384a893f3136434f958892c31a2caad474d8d1a1d324adc47d2a7525168ab8236926f08e4969812091ef1ac40bb8236914b0da44ab484989224cea404c18d09420fca401c349069a027ca8d477f8b36047a3bcc11f10be2184978890b299608e23acc78109711d36059821e85170114189828a8abf15442af867e8e6f1ab42d595950bf916f60958ef88adb01542b644efa6b24e3c27745bb809645022bbc0390e1e216227ec0670252078c0d544f189e213f416482b720d113f683b82af20dd13c678d8f1d05623c9a269cf1b054a3c6222dd05520d20aa478e43bd8ece0a7e3a08790839b38d471c80f11c990586289851f1dad01661ca827a80a31c6caf2404f80c613f2017c051039a38b4adc8059000e57fc01786df0e4a013c38287010e9a387471885bd2b5e390a027c051039a38b4adc8059000e57fc713802f0dda0c7c02781611c521cdc717873f2bd5013e0278725114e23ec4a593f309e21d5c14f8e2f0af21e2c70a829100de387a02cc0511c4e00bc36f81cd1c5a56e4106845108b6083ca568059077a57bc28785052732011c02585591c5656fc7098e172bc61d6471843bd805e016400080511c4e134c392831f02c2229c47d93f309e20a7c9a48e2f0af2385214fc7430e7e387c71987e3218d058601786e90dbe073471695b926b24e3c1de829f0f05016671480511c4e0734716850b0002134c01794ad00b20582269c06300ba3a9470f4059841e082c2b785711c5e016470a4161804a0144713802f0dd21b7c39281cd1c5a0c7cadc820927e623ec9ac938f053e1e0c29b8ee91c4a56fc02584d70e0a09ec70b8b99027a36fa02cc33f01dd014601780510e8238bc22b87451c661d2470f845d08b601c403a8e1506a238641fe8329079e33a4675878719c5014601787451c661d240e68e2d00a216ec4008e2a80a300bc3a084570e8a38cc3a4845b1c320ff4aef8e1f079e38bc22e845704160344194835100a100be0e68e2d0aee38bcaf8802f1c4a57b4ae784bb0a360f047158e1514f238642698e1d04ce00e40b0877900b24d9c308877f1c65016602c81cd1c5a1c9c18f95b90412083c00380772286387c70b8329024e0a44453938f09fe0a7c04d8e130aba03323bcd5f1039a00bcae78e2d1c4a146c7158a791c320f0470a85771c5e0c7c22e845708b6388c3bc80771c3e0d441f9832918711de6711802f1c4a57c40e695cf1c5a146c71593670c22200c7194161839a38b47188161101e388a398c00727010586718802f1c4a134c70e80392be2073471695cf0782385428d8e2b14f2386402c87030aee38bc393831f041a08243bc81f310120584398816282c313141c5816104f6589c44c8e1f260a511a404c20d04120594398c0070e611de67188e1d1c4a1144338845b0cf6385c2f483bf0b820e5462744d3abe20734716802f2b9e0f0470a8e250a3638ac53c8e1900b21c0c25d8001063e56e410486710cf60c243bc8e31101257dcabc8eb31c2e17a40128e130b82049c04d8c2f16b627e400280b711de134a404c7792b72) (ReplayFast.packedGroup 6 0x2404643cb9d520dd425a8f55093a0f2c5744b5d957a020c5ae4ea9927a00ec00880c495d34f945744d07876a455c1b98ea899271dbc4114ba581622e925b6c0d126d92bd65b68c9315ea310c683808302722584a15915c887b1a7c23c843ca88f2eec59f81391c0550fe2d9867ea87b2244924c19503b946de39091b7076d1c861db87210775395e2c585951b850cb61968e5722ae36ba72bc833065a20bc6d648c5892a03643c686b30b1614b44624bdd8702395a478c2d517b90cb6196847920e6511c1da88f1065a1a84989847920e6523ca1e80d509324bf40ba840f268e410c879806d249150f659f882f16794f960418c329bbf04cc97f4cef8d6218cc9f24449912a112246fc6b311bd30564b7882c865b377c677943d08f60cb49d98823104a1dbc34e8c15287d33be677943d876a529c23d832d2766208c412876f0d3a3054a1e466581aa1992a53c3b5192634441b480b108f60cb49d988231a0e1dbc4b0888711720bd413983b908a6523e1ba84b0982b11b4058835905aa3054a46ced705ed522603681a4a90b108c04181e0a9071274ac0432d865a2c92a1fc3b522ae32b2677d15719dd259e24a80d912cd0cb6a1f832ca8eb1a2c09c86450b95519e21181dea8bf1af40d08246a87f1274aba51b3891a12546c64d7b81a20364acd87ed0f2e37e46fd8d7b0f1246ca5eec78b1d6d0cb6a1f8bdd0fb20ed49bb94471bbe035416a835908da02c4a2f8e0d1c061a2c4b089571102221c45e88b9065a1e7c17b545f9ca6223c433882f23dd0f2e9bb83cb288f30944178c2287970f2c6efcbbb105e2ee21e5c2d506b211b41e5888112c247bc4178e0287974bc41e58e531b19305623689611bbd2f76a1f87d91a0e2db44b0888125e22f746898497182950fe1da943d999a20bc66745ff8fc616ac318817d0bfd4fce1609204a6ef124c24a8c24a5b32eec0588cce979f3df47b482c11f092d465e780b116a1305660a961ea2e345c41ac835d186545c662183631925457657a8d0722b719140f050b39c424582805c661123a171a769c58b01b2047a767c7e3128b16ac3588944876b0ed4592d15716493b36a1581e09b031a2c6c04da1a5fe0ecca914b1396262e441d987d9216a04e46d04ea999de4fcc7544bf597ea475ca978f9497eb2fd415b82c323793b2e3509347061e20a2752c48f126d39fe7668b0d18d139ce34584671b0304e410e4b25964a36b20c8c1912a952c964178dae874b11641d28316903f3b2c634842316251cf67398c6906ba33ba2e0ce01167a2ee420786450d160784a15821a876b54a499b83b5084a1704255943d0e7a54c4abf829b296e01cc478823f103e0c2475280d51d8a30943a887892361207e1da85c10956109439e957f053601cc11f943d296e11dc41183b125b11cf61da85c10956109421588f125fa0a3c3cb8e7f08ee1d649d9873d22ba360417f830f08be3fc440f83a121662c943c48deb01662eea6c0d3b31046456c1d9879d21662c9459e430188ee0e7c1804bf59ed60aac7bd45c18b824d7242dc13929c517061da842508ee115424e93b30eb250f4a00885b0b8254c4abf94b722de41048b587a31d891706a00914f0b82360242dc4e110b6011c18a45c1a802458c2e08761279517061d883af22e2170485a43b585460ed2379c6ed0de61e4239ec4770eb21cf21dad33726ee0ed2592cbb902723802586c40d08462c32478cd13105e344240fcb3f161a2cf45928abd0f120a3c059900a876b025c23b83b509651cf610486a12a46543c3bb830f103e0e9c11643b5876a4ecc229849917ea23c465c957f053639a439e807328360c24ac3866d0cd618ac60a8ed31d9e412a1dac47720e60ed2a1ec4770fae1df441143b5876a11dc96e92fd9b1a20bc6c5473d8e7a4bf2a18c45309650ed61da933799163b664178c88876b0f0c04b84771db20a7414d8e690e7a01cc0fb941b076a0c244114ed99db24cdc6894ed9878620bc2068d111d8a0a3c76c542d8166086aa00c35d06da3442054c675017202a29fec2c505920abc90553b5a76a22429f9c0d91b354f962d589449d83035c7604d858fbe36129e1c5051f694efe1c083f2a76b06540ef43018602117a9d6c24300da4be29d2c08d127a00f4112539da29e4104194916ea733500411f52fd8eb611dc97e539586c20d74644539388b20c5297ec2810e260ee25fad2fd19ce2fd458680d50106108c8218f5726e301949ca808ca5fb10349c99151051e2bd404181751eae43cc033937125f94e5600480e4a7274cdc5ee5391a7220afc1599138a7233d4c1538f50a6fb54aca715337851e4df297ec47700ce4cdc046432f8f1a1acc19792fd10594cde13f9336a71b01bc0399030a71700ec18a432b86560b4c18f845ea70f002c0d5537d881a45429bbc49d08ee12ca926d24f24961e6c9264c7b810631ea98ac4a326294c6e319931aa6db05bc123432f8f1a0cba9b2c17507a94d3e35b93a8865f0364197533b81ae1ad449b5337807a0eda994c8b911254bce0b78236a5b3305475251579066455a3bcc5910ef14ace2c58df88ef3399c06b8efa8ccb166c344877887974bc406a83cb0cca08e28fad4830e9947ce990816ca3df33344b08e00a2ff1d448b54d819a0e0a3c6c05157907638328a0c591023d43c622a831ca0ef19b4311505d80ca)) (q (ReplayFast.packedGroup 6 0x22bc42782d10f76568a224c7af0f6a0b4459695a288070dd4a308448872f0cb4a718e55164a4cdc3a18a9b25fa0dfc201882f08ea4cdc5dc8ccd08d602c413a83971c021a64ac38a9f904a1dbc3e682f52aaa0e6254dc82f08ea4cdc5dc8ccd08d602c420c8275153637a45eb8887110a22e44658c0705ea1f346494a9ba66e333413a8419177202c42358a9f153611d424d869d09721dd4412876f0f9a0bd445988b711764bc446588892af60e6410f8cbf026e0df422086590faa2cf414c842910120fcc9798c22872f11ac09e839712c11f063c287c0a9c720bc592847506ea1d0c40e832d1772354c6668d11092a0bc49918c22a9bf02fc11354d9ab523afaa66c30f06ed52b63ef8fd0a6cb4d3c44888d50fc24d92a40c48f092e3632a30c47326454d961bf840526c9517e3c6857e95eb354c6118d8b167a2bd41bf84970fc205d4a9b54479dde0bda9f2c8c907354e5e004801902d1112640e832d199a34447628d53184611a416a9377119e081c2245395a5fe56a40b451f5a3ea399a9b6c47f08bd4d2e38f87daa4931e8c8b5467188d619c45745171803600540724ec38c7a3b0a6d3c47f0f020c6c1d64d619ac2369c6934d61882a101c6b050bbab261fb2816c6ef0dea1e423bfc3610efd061e23f875883071abc8b84003830e000c0c14bb182762ec22bfc52d0b1615fa338c13d0ce1384623884b4914b113c708465d8ef2229408f84430cba217c4308913116a15fc3ce82f69fd7035c7114ea98d1a397a73fc699104939564178d528cbf20cc6aa42f181aa02c416a82f110c2223c729865f023e1ea4706475d827a1f3c1cd465f85aa197c3ae4da78816346232fc0b110ce0bc432f955a9b371284a2f4ce78f8a567c3f54cada366339c2488d12907f11d425942f188da081443388b5107e08641c682f09887123c46892f107a208cc14680d1068d2e4692488848b7f010c2df4b2d915e218a589c2c324592c3620c8d5495d311ac345813d0439207e01e81628faf123c72a4679809a211a1cbc88511960e5a1eac17d0d620f54a9a82368ce34d2c1cd45c18016004c046431b86360c5c022c04528c10ed69ca940118850e8600d800d018d0cb62e08da1076a170419683a1069e19c49b6881e8ce3127c1d345c187420ed42e08425084e4db41bd8ae9074217041da842506f64db458945c18b820ed43a19397103d17061da832d08f60e841c0849f0b824b746cd45c18b820314107902c8b83011402183b687432c941d0832d0ce2128c1d3c47b1b4212ca1d0c3a1074e11ec1da87d71cfe17047f5867909711f5e1d083a7065a19c425183b52b26455c6d387ed1ac22e443f190008b830ed45b28cac87430ed419685c127ca19c425183a7041611ec9d983a1096a53643eb83a307665204a7194cd0f051706196847b295a19c21d3cb25076a4f941d38ea901961a74055847b25fa4ecc25c88250b8215741d994df21763cbc2c88b2c874f0cb423d867109464f9458683b501961a741058ea9205a3d5c9b88b2d0b2245e42ae94b510520e9ca6f90b6a7cb0cb433884a32b0136168db8d851b1946de3f087e31c113fae21a8ff4995b169c6ed8ff6972332b40588b90980303f47aa4af5967a4d3c7064671980219c41da936d086a4f92338cc0115ea4e5c8db83a1876a0cb49a3849b08f64ecc4128823096a5364338869d16ca511c1d094df1fd5511ea40845f2c860cd47fd87a31ffd46de57a939707460ed4196849b18024d1c3ec94d9236e538c1d987d7288e53369a383b529be3fac33cc67925b1511e9a3847b065a0ed45b294cd288e3faaa71c3b5065a4d1c24d847b2b0e12e43388b6508be3ff419a879d1ffd46de1968c7b893653fa57ad3971b420ed423d80cb0d3a20941da8c010fb253643a18af498030d3c6008c7b1b37455c5c883b5195a02c49b6837b1fe530061da80ab18f6455c6008d6126da366c6d6502da05a46da9c3cea5270e032257ad2fd105e2bd2a6fc82f288d53666668d8b177202c42e052b3a7621c828dbd62b236d38461a68e110691376e6ed92b31bd13a96008800701912bd66128b3f191637ec0418ea48b832ee49b88e010b8204e459e46798cf220bc57a54d58d6e125c11b54cd8f06520418f8ed8a96b11ec3ec86991051233e24b961e8cf320bc46740e38946038a2f4c6970ad619e42f454ad894612ca071d3a501c6019c11f54a78e4200fc1db481f86f6207c8b0548f88de50ae21284b2a7cb39fc1bd91609b3706746cd5397865a415e237905698f70cb424d9580965b31ec5964485890a12a29b8cb3d010632229b6ce6118d331a46564ea58d6a035c2c88ea4a3df06544484c6986c631a262dc26f04da0d22586cb0d18b6103c56e4721876e1c8414351718fca20b2683c341280d067606b85911df630ca0cbc19d032e008a619c48f1ccd2bd60588bb88e871d0c619836919111d0e1b1836d19990f2e1a683470e865252196c3b5065a0f2c2128373084e2bd265fd1ef17712e9634b939696bb3d847a982ab1ea12d4600380e895eb0ed419691711b422bd4589c0cb16ca3fca57acda115d311ec34e882522ae2c4a1e5cd07065a10ac23d83b522e20ffc9d98da115ea0f2c5a88ae916ba02c41ba8ff296a30ffc57a83cb06ea2d425b2cba516ca02cc65f4b51896a3d547f9849d16a203549b89040a2bb) (q (ReplayFast.packedGroup 6 0xd8c61d4327864e0c8c90f4aa78652493a551c36706be0dac6144aa1802239e254fc013000e05aa11dc6b102fa08ea54dd5232a9e543a4acc3ff09651f5634c87d51049235e3e78670917718f40bb943d11ed22261298be890d350649fc8224909f213c711474384121d0a427c63d0f8305dc9da47b584521f6a3a1c6a123e5199634d822a89231e8c827444980da069a201c2dd29110fae05e814f044904be1f5812e87ab4f14786810b1f210ed6032915d01cd0e260048b508657002400380e685bb006400980e485a35124ab48820859b02c4224412f825e1f2c1c4423386fe08b624783d4819f2c941668481019e08cc11682d1167e08a41a78e212a1e548c38c8e0d25ba54a46c68d13076a322cacf828f0ea20a743ad920485a309841268daf118e3092116cb250466333c16680cf1c1a0da41168b3f069e35549a380ab25fe04cca87876f09024b746c6956b191508b69a380ab25fe04cca87876f2a461f342408261049a36bc612907307fe3684645822d1aa90b361198e0d019e2eec125825704ba309459f8daf093a30bc23a9581096a4b742598d5506a636341ff837f236e322c3a882cd030e54a46f58d1305a232b4059828f2a4e234c46b88671162230417882cf1c0603e434c88251df20caa166c233019e2eec12e8daf04ae2cfc1258c25093a11d46458c2f25ba36348db87ed2b02355425a8e0d199e4b6416e8275200e37ec166859109723a5c01443998d660364a2f42f188d60bc2197d2ff028e5364acd42f18d1651e2119c23316490b4600c8013031203a411f42cd8fda2d940658ddb0b4e3614811422d84ea08b213bc37528c108ce4178475103a033c11992dd1b16124413b83ff085632243f082cd2a5234441da828f065e37e2166cd531912033c23a823325ba362c666874305ba100c166950f25fe4d1c3b781331b710b366668469019e11d411992dd1b160dfc9e98bb9185e02c43f6900701961a7454f84b884ef11d496e8d8b012e12cc1a9849d09364f4c6118d112a1e38849a3834f040e1dbc66680ab1aa60b54234837f23fd08ce23a90ef167a127412b84b3096a2ee41ff8da106a6548ca878e2125fe4d1c6a987cd0ede333409980ab080608b6234956082e31a7c0a794de81c71af476340cf865a038c6aa8c8b1c1a0db40678c2502e236bc23184890822403c254417388fa3ad20b8c0e3019e30947068c8b06da0b3423982f12a1e061c3b78deb02e2338ca94934725ba380c68980ab290219920b8c1871bd6166ca87876f2a461a842398209184a322c1b68aa3154e0cb46aa8b3f0106105c0b882d706e2126c22f884f06fa02ac05e812310be21a44ac81731b1a0e1440187510f8105ce0ba8c4282e30cb46aa8c8b167e105c041859b08e630941b68aa1154a344c9bb80d5126e0484331865910be218443192f11216065445782330a82151c0b98171006602ac0568005045a23bc09981e1082e1d44322864905a209dc42c41db83b647bc11942f1965a0b3607180cf184a3834645836d065a35545dd846b059a061c6f5859b0e9a02cc4438865023e035c6fd42cd81c6383406787b5065a35546458ccf04ea11d416e92d9177630941b682f1161a1d447f780cb04ea11d4235869d097220943b787cd05ea22cc45b88bb25e222bc4658889059a0e6410f828d06fa11041bf86591b1a08dc214816f280d0bc61968d551916333c13a8c251c1a0db4689837526ee3a8c17847b5865a35546458ccf25b22bd2067cb250f6a231c24e87b501c63834645836d065a35545dd846b030e37ac2cd874d0166221c4328123023e020c0688b3f019e54a46bd8d128f6b038c7068c8b06da0cb46aa8ccf04ea2a6c5d8837b0f692ec654d8b2d865a038c6aa8c8b199e09d470684731bf61644a8782dd268e39bc0144a9b81c638345928c8b199e0cb46aa827525b211d416e8a9b15eb112459f4a9b88ea30bc96e8e090fda36343f1914c889309d41b68083082e1122466d2eb1a75038e19680e31ca917a624b8e5301aa17a20aec69b08fa02f40ae48c79c425182071d157105e038a427c22d1dee0c523bfc2ab1f81060e24881828eb3035449b45e9a5a61dfa223c4951ca50f6609b8bb081c7038c6448dad0bd2111c427950f2a461c6435080e308e21d64644832d08320f6467192ff21664c94a94959f03de3bdc14e875b17e90f66a308c230d6e125c10480e308e20cb49b88af5093212c446382d708be0f641a380d11bb624da463cc230d6e125c6f48d111d8a394c49b889310ca0464055853b045a3bdc2dd83151f1a4edc838484f9c42038a2f4c0e308e22ee423587591bd21d3444092f10bd24c8c61184971846038c72995291a2117a65dc846b01c611c43ac8de90e9a221c43280b306a60dc46888ed31bf1111ea9494008807322413a8ccc872f5124ab49419187a4fe42f442f3ab1e12ca16ed4492ad2208a071c32d072e3954417950f0ede548c3e68b251db21d0c666841908d209d407192fd06fe0e6446688b905ea02ac9a340e3999a09d419695232892543c239849905ba4b74666827508d210643b7832d28921f343a1937101c6308c24b86b7109e0bcc22383990806231a427c8b308074bc472c40e388e6038c7a842dd88e608243a18375080651841be8ec508be41543b582dc8f6b548ca24913a8893112417a88b71176) (ReplayFast.packedGroup 6 0x4e474642399df608e29bbc37126ed50b623984ae9c4f1a1c71352d9a5b213142619185231e14148ce541987021c829fec4c509864ff4aac85051f57144c7d55401898a130c9458fbd0a3e4ac29fec4c509864a0c90f92a2a7f3360409c8ecca7ef11fc4134e2784b6389a4abc68704be255a9f8c2a90051389e36493551c4d223644686c8a7b304dc0ee475989261d629e9d2f11c114c7634587cf26394f3e574952b0b8d3ade16a80df1d6d4f162c49552a69b13348c243bb88de0eea992c37f080e1f8c1164fe98d321792794c2090d424c821ddc381084a0eea4ddc381084a267624c83f292eb25d44dd8177133915fe2bf891311013b1e9c88f7a8ebf096c09c8ec68993097c36444918dca1244376875e898f1a4c26384c926493a7e7b28fff01e2413a6bdd04907a517d6296858b0be929ce07980f91e2529be79481051fd107369a481cd1d3e3852524c371269912466bd849114de29cc524532584164c92539c83714e53b264f280d5144512462488ec927871aec532c6930da512466bd8dbf13b20f4c6bd8a6f14ca035c82586f309214ede90190f88c471ae431150eb893a43aa9bbc49b27b13b2600b8ec8a6e31aec9b0c6950da541c63849070a66f0ba473653258d7619fa991c4a32b254bde33592e09af7003c00b80911af613142618d3b0dda1b943af4d3b9a761444293851d250d35ee37686e51af61d7c97b4d7b8dda1b943af8d7aa5ef131426192f725fb140c2878fae9af713142618d7aa5ef3ea4979c51b1f714ba63c391a0a5b3131426192d92306142c8c452d98a02145c8c9521f8a3e4f0a90bc0d7119d0f7e2518242827f0f7c09f52058dbe1ba43c1461d80d218727f1d305279a3f8c14950758e0a1d5a824c6bb0da538067008f251ebe03ec8244f25822203fc7924e01a0ea3e4c07c91689bf338046fc50bba9fa42ea29dc53b05c900ce3838032a407480c87a85f12331480e2f785ed220120168cd91a3100a45e28ffc5e52a66179a42cc03910b1429634990a4a39346fca76453f83ea024a27bc2b700aa13da02ec05d0ae24d82019c0330a7d13f61e185eb09f9471e13186c8a37f0124a6351b7a36e1e2c3c68dd8a36f371c3c48dc48ee71d943cd877287bb0f7414a51678e8e1fa28aec7030a3e521a8abc7f7015d44e69748f8299f704a40f381aa99cb33ec3c38cf88a7f14fc9e74a4599ca1f7c6754a39948a1f7c51c50b38dbe1fa2852c475104941c617493c8984701a461150238e3e3ad2112c473044913de39584f6a01f2d7416182b72271305635b84951d561e3444a8c14a00f04e45c88d809fef09743a648f181be23c27f2c6bb093a090a13ec0350e1a09f2022c3b100893efe033803d29a13eb618385dc9f071cd49f84f7ba27a45441548f569e0f00e413e4ef98d72549276fcc8f29813b6634b85e29d973b2c63a43b988de0ee42594ecb810a2b7a763c21b26aa1b22762c4751045038e24e80e29d6b1a3c32592f69d471ceca174e019c02147c289923285370a7414d86df21493a4623f8eca8bff1ac42ff4e578b32395a746c68d285939ee7f28e909c6f00ac71b4e53849e394a11dc48f047539e6239907297331a3c5cc4059806a0162713c46b1c4d39be0158028813b018c04e430b856e0c2a667c6b32b2d32b6349957098b700e4a70480398b6200a603c469180d17d624b85f4954f32b46674327864e41b484f832520e90c9e1938aa724050b1616382c505723dd21fbc44b07ed1aa635486ab0d4a308272cc11302023caa72acfc701f24262729c48911ed383603994049c13035476f4c8f8022001c0624c3d8ac630f25e7cbcf191e3c5c08a90469c070b0c15492169c0348dc283923c96cb2d9426d4dfb9a7635ee7d68d7b1f9134466888fc905623e0a6fccf951f1a14147c74deb88f620a26f4c3591961376e1af8367192d0ee6229844b077136e600c800b019136be09681649b5b1a844144d8d88de4fda666cf5522d60adc8a74bdd84162f722b3c5df060e159a596cccd165934ee69d92950a0e4aa26bdc5051f6d34ee289851f2509344e3508eac8e2f1c4c38b83b89a230abc164921a9a031f8c8984b65809a2d925a8c7e117092cf67848f8b021e3e7a1d2c47707490f5623d95a51051043659e83d5278a043408b8f06967b2d4459e4ccfa3aa480c1548f92999b4ff466682b1058e3df2666d3fd1f0a0ab47d14cbf82ca1c82656ccad1f060a947b94cad85760abc8e34c938e3a51ca647cbcf01f6040c7ae4c8b80125872644d2a1256a144c7df4c438e36136261ec71b1cf52f5e5eb8c3d18863fda599c6471665310e0788f5c987b03dc07e8f00984b01ac611c03f01213006446823697af411c7f081091e2d2f3e8208c0122cd2cce31a863f16652eee01f942695ab2b542058ad697732ee45eb8bbb05560b0c5e74bd797720b2c15a8bce97773db415b91be97732ee45dd82a7057e2f3a5ddd20b05523e8a5dcd1e123920acc7ba4bb197622ee415582c31f052ee67b982b7238d2ec68fb8fc90552486a5b2c477008e012c6804b5196a23fdc0838f5c96a3043c08a8f00877f116422783be967b459c7468f54965b2cb4900920505963dea596cb2d1f2a0ad47c54b2d856e0acc9164b0d8dd616d257ac2a722752a8e5518af4870711e410493330706117a57acaf506ba0d646154af5991e)))) (q (q (ReplayFast.packedGroup 6 0x12b499944a986a6109c2148a01140a122423184a911d24bc47338a08901309b4006801504e209ac8a88f7b101202328a8c4a1041652cc999514f9eaa0db45064f5584da453c135913b001a005415480911ea944f6136826b227a45441529160a36f003400a826b04da02449c84af584da09ac57a914ea2ff127c1a850ab84da003400a826b01223dea4b8c4a706d625c40068015011a3d5470d8373093e11ec9994971815609b4135807901064e447bd84270e3a25f423c822b016a1a7c4c4471d92e202c44be434d893e0b5c1a6820908fa117c1c283870e3a02e405e8022a14f1624a8e4fa9816a02cc5b44a57869a295c1a34ecfa5fa3ea2764c011000e031a049c49d0d764eb47f28dbf041611d4627935d0966253c0494eb182fa101c3f1848f261d362e3188ece9afb1394a5c4ce9a30245ec400917c994f128c8f5457f8afe1d322c0c6ad0b1a13942c0496789463afa45bc8b71ac622f64198d8e916f429c5fb86a11b1e22dc1d393131b42126c587809719d20d4c7108ca705aa3b2444988c112cd22dea9186a108e641646c592e10b7a04cc9d580ab0f9a543c3b782091a3622dc25984b508be51b41ff835305a6329c2348c5d05ee09d4aaf48b7917a025c24d8ce91a361a8423990591b164b840998d8f275602aca9187cd2a1e1dbc8538bf7116e329c0c38d751afa2c3c11481f31d62360a6becec9112621341cc8d7c916f11a416a835905ee22dc465957b18b922f624d8ce92a1e41646c593ab1a36363c055876f06a63884653846905aa0bdc45988bd12cf259c6be45f5840e17d2794c4730d2a4bec79492e0a14f11cc51d92ff20b2362c79492faa0b320c46c74f299fca394c6df4f1d81625234ace471d85ae0d1c998871d0629239e35d88e69d9309342234ebf8d7647ac00782429d631b5c6ba86890ede160c6be852d14ca1a8c35d86b91b1e2fdc6c3881d040e16aca6b80ab01664d1c5c3424f849e122474ad43d046d39c623d88249cb31a2c09e93ce99df05dc6774e5580560aa402a930705250f261e483c524110f1e88b83c722190c36186847506f5394e04f8043001d38fe97c844b045533de34986bb09024b8497d95a923d6090c04f800e99cb0b5c9a1844b062d33360da89fa90b31c3c4fd93e310b130060389382973b468c82880fd1ecd2b4e72c8e548c3f1ae430f4aad8d5630043644a95808e30f4270871f10512a1e3b480a30a69003e00792c481c7003c07143d5801e0f52540c00f1e390e0e00783828fab003c3ea4197801e065a268c00f09a10cbe007832e94d7003c75f4a5d801e3ac222ec00f08b9200e007880294af003c9f4495b801e256a0cfc00f033d052e007814a947f003cad24157801e055a0b6c00f02d91bee00786fa8047003c0114a39a7021ba429a4a2783da58cca7385570a96182a511c5d924e5287602084da93f700ac029808a89df04a40f1803d09dd0f8e19c83e293ef27144e48355138d279639490748e0f1ecc383803905d256d24ecc9d913ca34343c38d0e93cb1e343c58e0a93b337dc67f87891be9261e8db8ce519ed178e2d6864b0bc5086e09c821a908f01342ee9445108d0bd613a82f492f325e48798f57036a42da4bcd0ab1e6606cc7a1497592ea2b5c20a8ad292eb106c2108c4a8e3b003c38e93e8921b002ca1947f3999a1fcc7b082af22b11fce16482b11ea51bce2fc9190801f003c379883b15591bce419800f801e1bcc52e46f7923e2432379c00f105e295a00ed1a1003a463a376d2f11ca51b9697f954d2a451b0e82c9072802f0db40418120801f003c00b80ce828b12640a2453f884a4ae2263c36d22fd131624d83712685130e8af91b906524142179d07d24120ca492e416188da36020a2c425028903be24b88f681271b0c22f402f973a00bc15c82bd054a482a017d22d054e4fca010c2f3012d005e41c8016803b15e4823401790622ab2007c6930dda1b943ad81610d72008451c86ed0dee1fa400e802f098e005c00783d30122130ca0093fd0a1a14042858fae804300740b086b9005e429426389e50dda13140108017001e56340d383d32616024c9fe853f12ea03ba29fc4c50986145c248c50b0a4a3ea2077cf490a1a449200ec1610d7219dc01790a508ea131c37686e50042005c007801d01de563424c8425034e4d7414480d32616024c96c89f7130e2764535900f02ee43ea077c6ed0dee1fa437984c51472468c8cc91b90f5215bc540401d82c21ae423a84c70dda1bdc259849b09321fcc51c8021002e06bc3769373003a03bc37984c5220246648dc90511ce2457a0b0c6d5005f313c3b78475098e124437986cb2642115c18f84b30ec200bc74a8e930f4627ea017c4910ec2005c00783d30a7e1314261802f02c238fa4bac97504ae092c4bc49e588e64b84a4384910dca1bdc2638f29214a1ae4a5d9563093228745568a8114463b244f28a952c2628fa50ec4911e521b2c00b801d098e039437990a7143a289c9098a86a14f3ca435c84c7002e1b9424886f7214a52ecab184990d96007407286ed0dee1fcc3798a39258e429c08091b8a90f124437286f70936558ca5d90a4943b1e243c38a1ca9031aeca3cc4a104853e1615d82a5057a3e12916d201055648b23afc6410ebd51ce21590729533548c2ed92fe947328e43f087e31531517e1ee8900a893) (ReplayFast.packedGroup 6 0x9bc00a8271003e006c24c84752b1a117c04681cc8037005400d80e7205a0d54137826b09520634202847f063a1e04066435584da09bc8bf40cd8952005400d80e7019a3f8405988d314950336816826d06aa02cc7f88fff065228845128837142d007e8168015003625f407383a104da09bc13888dd06a62d5c1a5801f094a4db4066401f84de09ac23a8315003d23764be898111ba20bc4f3824b1381260646986f90dde1fac00a801b01ce25fc52c89e7150611d406b90511c9a41043ff93330956410a4bfc0150036039c4bf882f13c228ec06b87e120a125fe4178a7c92fb25f41058a0c92fb234c4bdca53105e2962469c83310762aa23ccca6f01aa3bea202c9bd134626643cc89b287933dfc1558fb8843b119c346821c873756143674355943603544ed432593123ff4175c2eb1fde0ba47f9432382fa362a127c16f0bf9089e31e824e834b02c410c40e58d42089a066c9ab14a60da4502401f87360394066849b093212743778015003e1be43f583231422279c5128359064a55140d2432584da0f1c21589fd11a62652191c6f9019a126437787eb0736039424d849d090609b400a801f012e10ac0d283c913ee1adc1aa89ed12f61f840ba911106460c94977435584da09ac3f0835512fe05d488582a522210d561368355051e25f40ba911087930f243f0840491a70a3c0ba910c880b09b49049117051e27240ba897e879327144bd87e102ea445a1e3c40507920f1c88943c9879e0f249004405a4620f2488b439b819a1264520882f14750396066849b0932127407289c71396273c4e4839b13890396066849b093203945188a11148228944fe839b84da09ac1aa828f04ea46f2072ca2b019a126c20280e5073627fa072c405003e033424c8015093a069424d801b01ca120c37786f90fd6234c501898106b20354126904091a709b406a88d306b228044be824d26c9234e834907d079e40d2202c405019a126c00a801b093a039451584990dce1be44698a0306b20354820907b04961f6c67189a691a71be406684990dde1fac202849b002a006c24e80e501aa234c1ac835d13d5234e3f0907c880b033424d80150036127407289ff1426126424d8a150dde1be413587eb0fc2101413a89ec880b419c8ee80ff22990e6e24c849b142a284c1bf848312fe05d4202839b11a6541a1cdc49909362854202837f08d223241cd8133026e4bfc4d14a738f1a037cab94a6f8d5609547044a2b819a1f34852844b1456209434c883114621f3c5474a2b8f9a28ac3e78e7f15150336006826f002a09c400d84750706117c0008b570ede12e40664a5d85623dd2506c49d08ea4cca0d6c1ad039607540eb8f32835b06b47d081c91e6906b60d681c72199274e4e98a0d0376071c8564a0d93a63cd40d98f46941309344f049d3839607540df8f2c933f074c0dd911a895312a44cf89d293e31a449f049efa01e2d748ac82a9228d26ae1b3836f1419267e12e899891bb278412589bc901329cc537471d81ae45022fac7cd0735093e3588177049d0e86006801b018a061c1d044a984a6092c4d544118d1217d21c6c6890a5a535a1c1c20909024cca0c6c71d04da003400a826b003606344f5838d07fe0e0c0628fef1fe2453c15491511e02271c254808c87071c740c6838d07fe27ac006826f002a006c2328a0506d63d548a88373138e127c2548383086d0e364f5800d00362374062838d227a11941bd438d801a006c06280c913d609b400a826b2722267c49e8a0528461044500418d8e3a09bc1388809031a38e41c689f1093211d422f438d8e3a0e340c68ff51c72202437786e70df209c425383671fe60dcc24f8a5d08f62bd20c6c809071a1bbc373800d0df209c400d80c5041206344f7846506e6127c2408a5c93df45841b389f1093250b20c6c00d003603141048809071a1bbc373826f002a1be4138826b133e27c41b38a0922763a140c68e81093e29741c1822313de0e3c85a418d801a09bc00a801b094206341c1897b082627ba742c26d04e20fcca0384a11d0327b48b8930313892826006801b018a267c4f883730412282423c8af5882a27ba504c49f2665267e24c956290130e3438e800d00360d8c46e80c50412267c404837a933f2bd489e48dd84da09ac7f78ff1054e3fd21c6c71d11ba38e41c683631eaa28241bd438d8e3a237471c838d0dde1b9c37c827113da127c52e847513e220cc4fe48dd801a006c0628481001a006c062846504121bbc37386f904e2267c1b18f5511ba0dca4cfc209071a1bbc37386f904e227b446ec49f14b911961048808871b1c74006826f04e2006c1908359133e0314104838d093211cc22f438d801a006c38e832106b2267c062820905aa0ffc137827106e63d547408e8513e211942438a2d11d24bc446e838d08be12844fe844713890e36135913b044611e485a838d13dd267e71c8ff314120dca38ec0ab0e3a4d1c4cf4f7b86b24c0a0e2cf3d038a3d7a4c4c2eb22920b9c8b642eb85de0bac89d471da36e1c72404c49908e64cca38ec80906c63d5440490ab0e3a10a41bd4971a7e2455238ec0b5001a00540468971086e1264256871d0106386c999471d81561c749a9898892e302c4055842512e24d1c4d54809801a00548a78809138e42ac254808d12fa020c70d8a09140a25c421b4a098932)) (q (ReplayFast.packedGroup 6 0x1b84306898885c7013436d91bb05271d8440391b483031cac393915f237201dc4b4405da35a1d8440991b4807300e48a6829300ba060482842939ece00e48a68115020e468ca78900081eb20548c0403980ba41443b091b5218600d415e80e705c602bc01c894b271e227c03e900105be011c2b187f080733d9c01c915f236a0af407a91990526041c3d390012372027c45f40f5807203d48af42e39ece00e48af91b5057a00d43d99071271e252c14980f523310a4e28989e481eb01bc9ba405d80ba453407a829285c351448cc40f5808200e48a5915e80bb03ec7b38c2301f63d9c3918761236a457c70988ab11fe30948cc805d2346026407a429381f63d9a07ac0f5200109ce07e9050836f53740db420380f203c480094dd173906de078900083030134a13414381ce3d9c154802b0e2a001c03680712202466472091ad293a51bca6490c3237616dc0da81270285016e02791b501ce3d9c154805b0056015438a8e9b13e604248008047013e1584a6484dd0046154c2d7867f10864e7c8cc93df10aa226404589a3235a52742eb90c3013b01648dd405b8e2a1434a509198809f016c800804f1ece01940238090809f016c800803922e6027c30780af0f620aac38280d11d323a7401585251c7613dc4a5894906424e3c982807d04f60bb4171830b009e06048cc405b81ce04247b340398072463404e8f6700b64fd48cc40e78082509a01cc0e70072468a073c1b720a2016c8cc80e7253e46e2073c1b720a202747b382a50e5e1eb4073853b200200eca06838d2369039e02d9199013a3d9c0358517271246d201cc1b720a200e404e8f6700b6466415294af07c246d48dc820300fa22649c793051296039ca8191010a36518c8d6420385be0ba417380af20021574a1b41b780b6466404e8f6700d603d4a609000813b02740db91b4813b080c8c6870f00aa016c8cc872b0a3e1c1c04e83fb015e0c8475791b88407015402d9199054a06dc8da82030c52384c8dc929f20a1080e01588a7271e227c838900110ee02ba0dbc05b233203eca579050813b0a94395851f0ada4c1427c405b813a080c02d8f670a1a141c8d1918d29ba13ba02dc203013a1cd403182a5036e463401c870f0a02140c8d191ad28ba460402d88a7271e51a48388e6d2946400405782df23761574902930a80b70a4402d946506424144880806511fa50e20dbc09d0e2a080c02094c90b6e0a9413991a30a1246b4a1c945d289e527488091812376430c01a8127036e050a139c09d0e2a018c1528bbf29ba02bc800827911324c1431493c12371080e04e873500c60a941a9827305ca3d9c14991a3040646345df94dd015e0c6480082eb04f22264982829106c232ea101c2e51ece138c15282e1040621cc8c042e5822a468c17284ef820e4002172c02b013a0a94a6e918d0e1e0b9444c88ef01f64f2470c905105be14dc4d542e58e6a018c9828629052246e41908796813b46d427e82e51ece041c04e42e5a36a1c1427e95dd0e6a0a9474c8e9d0526468c277889f11e2226445087b3260a4f3447a80af1c263dc47c18bbf0d5a463417285770a7a14e485385ab24fd13f68da8735054a144c28585051ece468c8c684ef0082024444f806511324144982805a89df46d4800809d0a2614142878f67231a46b401d855b01223b247528e6b0d3611f42ec92e0813b4004382873500c60a9474c8e9d09de3d9c01584f9260a21b42b690510642027c074806d22023f8c04e808a89f300ac382889912924f241b4875689df1c1439a82a509f24c14a388e1320a10a4e152902f20a201940879001007651c444c88ef18b653a48c642038526430c10188f3113222848d693cd11ea3e0c2bb85eb0b6e07ac32a42938e6a018c27788a711f60a4c27e8f82871b53ac8f882e1a3320a94170945d235a189c9018c7085c3440438782a51d323a748c0893320c60f14453913926b24e3c2f985f70aee386499b82e10b160e324d5c7f12b52032a4d3c8132359268e0e781c32186394c8804999800e4e0a4cac4811b59264621487ec93131374a6489818aae152c4bfc5cd0cfd194633f83110d9619424bec00b000e06aa4bdc03f10d512de25b91c891e30af4b0548df893e11641c38a56819b163c0664323891e0c8a10dc68b0435237609e931c91a7082c98a47738a224bf237fc6ff0ee51ed628b921e8df30d6c478426b8d5609aa30fc64b0c3d0e0e1c18cf68deb0964739453f893214fa2f1c68f0bc50176285805c8ddf1c3c78346e788ce3fda13ec39504f9117622a845c8b2722dc5c345558aaa2a1a04ec2a50139159e9d68ebc87af12341eb44a98c72333a252c475195911965509386880b310c5b243a18612159a1aac40f1d8509c63568ee684df125446f426b84aa390a0e6c839106232320b9c481075a1e0406181731dee39420c6d5910865039e02f86292372512c8d8408d8b264d32006c00d011a033a066c35901b2255a046c83910622aa200fc46b0e990036469800c80374974917925b0ff207cc927400d803625ec0068383093638841ba401b801a548c1c184810dde1be44bd946108ca126c3f5801b003e023455483611449007e37a86ef0f261be43f5801f011b25fc4178a091321007e8b8826d13ce28944ca824d2739006e37386f91baa1ed200ac5b5286900364be83a1001a) (q (ReplayFast.packedGroup 6 0x3437d4023801a008a02fc05f0e65080ea4c8824836f013436d418186be097455a41438f1a3ada09fc4d3055e0aec82940fb8d764ce207ac7e30065039e8e580e724420aa47e940e785860aac7c3409d84ea0e72045c47b0fb501ee3ef803280c316b4325862480bb128c9b6405b84fe2a0201ac3ed07d2117a019c761236a03d43b091b5006a4634019851f1ece146ca2e91ac80b320e40674039a5ee090a019c0390ec246d440a8033230100e614991bb00b6400402e8761236a00d48c680391ece00b402c93591dd24d1c0598b9e80b700e47b3805b0ec246d403d914d00c203d203dc035231a1d848da870300723d9c016805926b23ba429b915d0b6e4e3c736827b05be0e2c912406187620a2a02dc76100b646d202ec0391ece01649c78761236a00d48c6802d26b23ba429b8761236a201c3de87af0f4646ec8b980af23721c64a458761236a00d48c682df061245341618e6c80671d848da8035231a00e47b3802d00b24d647748537271e02bc0199001100e46ec022914d058639b416f950f0195016e1618eb32299016601c8f670ec246d474d88a711f6016c8b9805905960adc161918122be4534a28919900f646e402e80610022001ca9883a90eda04fa03dce9b238a414419c806f11fa526a02cc05b22e6252c4538035231a00e47b38761236a016499687a323721e5c030c761236a0c8419d856d22bd01663b080592369016e4a58035231a00e47b38761236a0b24a8180fb2372414494f91990e52254a01cc761236a269c01c945d2301015e3788782809f16ac356852d0c2900d602791b500b600d402791b5293a46b402b8f6700c2466414680630e6a3efc880920301ce4c5c82891b9098602542bc81ef09e6460448083c507b9018602b8f6729d6013c8da4057806a013c8da949d00ae453489b91ad2302536c40891ba80af013c8da80572332530c8af806102864e22030d051009e080c8da4057809e46d402b82a900b750848af4057806a013c8da949d235a144402b84e30056016c8af807b2202480c0e1808b10ae21549c793cd00c213b439691b9013a41442b881b72345027647c834522e643b483880ae80f7016c8af8035009e46d4a4e91ad12aa460404e94db2375016e01a804f236a52748d68511030200ac38a804b1d36390439a910100b6468ca6e95d50a964004a6480af0ba61c2413c82ef00f6226472a81b1260a0f0c0788e1720a20c8411e840280b700ac01a804f236a527402d91ac830300d402791b50e2a056602584dc80b7390488080fd20a201b402d409d8e1a00ac71b8391057e226a02ec2c912d245ca027c03529b646ec407803529b646ec027914d0bbe17640ac404fa30202747b3804f22be017428982e080bb013c8af826d00ba00d4a6d91bb0096060413985d910fa5324aa08c6f0dbe1b8432b86910f9e0f546264273806a536c0ac91ba809f00d4a6d91bb009e06060f98158809f00d4a6d91bb009e056640691ac809f056404e8f67006a012c74d85d910fa532436f804f0a2614948cc91a3099e4d9a027c03500961764aa080af10fa02747b380550e56017474d8ad9009e06042ad854b0aae04b4800865104f2466444c8fe302524402027d1a3009e2e720acc09d1ece017401a801302b246640388075220209cc8d68181173909ce29381c315b1060602585d9144621f40b283ab0ab6155c115415980260154395802b00ba00d4a6d91bb0e02144c56c827323460564828806d2202070c7f191ad11324964511415981e240042ad85a4813b51ac01a405d806a01748c0807d229a0b0c1558f670c3a457a03ec723237d017601a804b05960b0415a8f67229a457c4bd87230bbe05641444035806a460401cc761102a46d201ac03922e61d848da803500b31ca40c09198806b017401c91731d3601f48af82e51ece00d48a6804d0e46526c0bf806f200203c4828403580ba01f48af82e51ece1d848da82c305c6400401a8761236a01741728f670586430c148852510ea468c9c7855b00b258cc8dd4035807245cc03e915f00ba0b947b3809d12d246e43b091b505860b8c8008877015e1d943cd8705218600d413389f520ea252c9c786dd00b209ec3e191bb07161c7cb14409d8ec246d416190c300ba01dc03991992202144c6668857271e51bc04e42e5808207d443542e3807245cc03e915f00ba430c14991bb289e3d9c17182eb199a03c48809051271a0f8a171c761236a430c148852510ea468c9c782e48523144c8cc935729a64d8cade910080fb1d848da90c305c6453415582e71ece01541748009000e011c800807d2376016444c9305052203c419080e920a101f6174804720020b8c8a68761236a0aac03e82e71ece01748618e9b05d6042466691a3144e4402175c761236a1c1442b943b271e253417287570f76468a174c05d052646ec38f85d7299109ce027827285cf517402e407d85c6453402e807d28ba3d9a03ec761236a0aac14680550a2614948cc91a300fa0024003804701ba40041728899260a0a4419080e909850b9602e90c300b209e48dd8051015d01f602e8e9b2baa02bc03e82df05de400404c855b0dbe39ac75283f10baa0c449b3407dabaa02bc3b091b50556430c01a828d00ba3a6c03e8899113a4c144a8829106420b948dc84c30dfe0f0429b86df09b90b963a08795285e) (ReplayFast.packedGroup 6 0x5f46be92df226103d607a8a7104ae181207ac4830362160c36585851206244c12b80f50786195c542853913d116165388483152e18ec2c1852a8af3130425e860e8ac708545484553842a154c5488ce30d2a084454c86d30dae15dc4cb8a710d46160c31d84ed0cca24aa2a9c2150a93120c54b4215842a15244178a8c8a932a6436b8c732a2108562b182150a92154c24184c1097a26dc4d789b9133618e43ef85fb125e249446d895d214a4ecc3e689a51d6226a4ac689730836206c3aa89a08ac708542a4848305d226dc5cc80928aa7120c35786b713720ba44ef44fda8f228d210ac615042a13f22a4c61509fb20bc52a4215842a13bc3ef86af0906130425e84fd2b1a1fb401983d30c7217ec49788db105e2a344f18a3d27663ac451744fd89fa18e431e898489fb1f7c35784c1097a17ec4978897105e278c4c98497042f092447b421589de1f7c27e820509063f940b785532786024c24e8fe5097642ec0198217042a193c0f38a771fda43542b18c4e89df120c27745438932523a27ec2050d1a17cc2a1857908e219a42a48483040a1a342f985430af211c43348a890d1e1aec27e86d28a93120c534868d040a207426084bd097e277c35b88e114f624542c2857d0af6034406f87850a92287a334c5f3090615142a986390c7a05bc4c28fe507a616bc96e8a368af3120c5058579140d17ce2418615148e29442bcc6390a89150e2bc93c30a85154e40e84c1097e1abc49a85528a8702dc3468205103a130425f85430d5e1514334863911160f4c70e45438d1a081440e84830976130425f8a6913be1adc498890f14f616142a145798d1a081440e8483098212fc31684fd0a8a2a244ef864f0d6e263c33482490e19151640e84c1097a12fc35787df2a1513f6316868d040a3f940b784fd0a532074357857889fb120c544864f012513de24c942a89871ae499c448389061c0c326864b0c5a12ec27b84fd0be614a453b898b0a56241448e87270d2642944d890b10f9a04cc26145298be613f424187030c9a192c31684bb0a522634295890512161c3c4db93ab01561514394c76f189d1c3e25d84bf01661a342a1452989fa14a22f9c4fd09ee1c0c3258a5f14ce14a634484830e0618b425d84c1097e313c852876f0f9a17ca27ec4f709fa1c3c52f44fd89ee16542c68a7489ef1c0c32584f7151a20bc54844f789ee1c9c491888b1242241c27b87030c9a18b40c3852904ae058450384fd0a5514a625d84bd130a264c2cf85288e4f1a2c24187030c5a12ec26084d389a6170a27bc70709061c0c326862d0c2a25cc4d787270a56241448e84f3105e13da393c707135e16344da47078d221ae463986d48a731ad429c4445888a298a27eca0f0b3e281a241c615148e13f424145578c2a291c27ec58d1499120e30a8483149913e61ee96331041120e30a84fd13aa1c0c32689830c96293c31695a1146a120c3598a5a8907185425d84c1097a12fc24191eb01a215f448a8383123a13e2241c4bd097e120c2518a5b14321f843c6891689fb1c0c32686151306093430a870714b5111626084bd097e155c06b86b5088a13f2387c58b14c51c364458e1c8e130f3c4564707892e155a302c4bb097a06c432480850c091c0e35c8a648af3130425e85788e031a4482440f581ea2a5a37fc71f01311bee34886d280c31ae403046f78fb20eb232bc997150a290c53895a109422a5c35686568dbb167c2c88a628ccb241c2954657898212f425f863b0a56240c48989250afa2db42fe4651a85e4e0c36f800709b918a626e85e28c4b1d141e0430b88fa258c05c92e1017a0c2a30ec4db09b2001ca2646059ebe461c30291908aaf035c2ab4615906620ec555460f87da3bd2295c4bb097a021429545af878616ba306c7ed0065181602085f780d6023a2f9c5410dee170a294c74f0a5117564cc84da8b97081447045c98f9e396207aca430fda03d22d7c7ed0fca00ca2bcc3ed124e17f22bbc9e905d2270a2b6c6930da91586492891a8aaf12f425f86b526f6399a2a9c4c1097a1f7c302453d905e29fa29dc4c1097a1f943024539897a12fc06b857c89fb4f7449844f9935a1a2c09c85c489ef12ec52d90a50f9a130ca3a81332952270a279c4bb214a1f342618133295226fa277c82f152513b626084bd02ee17f2269c7cd21491346041841703c1133e23793ee8987172432d85ca8807100c06c80d5182d100e68180d717bd0fee6cd87e887e302cc70480d506c23bea1f6c4bf098223821f4c65b0cb21f7c2fd43e38eea08f21f0c40b081e101c57e43cd8d2620a2027c6bb032e090a016c7350e1e00b442c89fb10ae21549ac938f260a4f3470c8e6d04f6431c70b95d91c621a2423482d506fe0f3402743dd8ab2310a1eac4811a250eae16a835911890ea62f885ed22310e76011816302d202e4332439188fa08aa031c06328be3dc21c6d119223a17b488d434d869a0e3455c813d16310e3609b813b17350d365b98aff027234ba197c18706f500360068e52861700344b342ed801a3afa175c00d06990ba60068f28801f003400740e3801a038a173c00d07a90b9600687d485c700343a14197801a065a170c00d09a10a4e006832e852300345354279801a47ca0cfc00d033d052e006814a84e7003451f4157801a055a136c00d12b505b6006816c847b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x373a0b8d09701f23f120abc71305d213f40ab818d02e231cc2bf418d8e26055c17486a1216213f43a1935107aa3a942d385851b9e1fb40f3939b1009055e3508713093a42c4ad4935108ea1d5c05d876502be055c259824f031913f627e86dd1c0d1d96389875705d2194c0678c7309fa2ccc8cd47578e861a84389849d26a2082423a83d514f2373c050846508be0f6c2594743918e1c4a39bd523244a543a11cc0d704711cce63986d68e5f10544b088d710ce1104475472781621de2389c7130e4e20cc705472d860a413a395c4a307051c9e41d87139b521c464178daa8e1f4eec9a5470d817a008a36ec5911be51b0e3c590a68d0336ac3f08d5e8cd3382c3f08d868ccb0dfc20388d68be717cc66546578b860d74317cc590fc2321a0c4c18918820db4686418986c20d7464240a989460b5c23e83eb007209c414882e101524be201cc189028e00e210fc46b043d185603381ae8c1f3b249fd4605849600ca2fec5a501f50fae23e83ea8b0b11cc98685852b3505c634f935302e242c405d814705c209c22f9c7e11949172e5a88bb68a8b19e42b543058a8a2f6c06c8c1285f70bec182845e8b87343c3f08a4489e713cc61045bb9bce1f846b945858cd63ab22bfc7970afd08960a780bd044915fe4ec91a08a7b162c06b853c8aaf035c2ab84390ef10c2e04a8bb881eb1a54185400581ea001227fc0f509fd15ee3f08d788af311f402744df8166092c29d41a789be069a2bbcd6b1ba5158e24d847105ae52ac15145578d6a15fa2a9c1370272351a2a4c2d506b20bda2a2c0d501ae33fa2a0c8cf25a6046a29ecefb119d14ee06a811f10be2184978890b2996382229cc479009d13f62c784fc8a5705d4556452981aa124c041835d126d13f62d08df489e71f845f944ef89de32441b18c4089df0d641ae8c3089db0514706853e89c3128c653824303120a42027c69525f64b8402184a1009e027c8f544d3a5fe00349a344bf8d6a12fa260c3532ad512fe3c580df1d564de485340938d76127423a80930d86299225ed2ff028e4d1cad4827101760b8225dc47f030e1364621871f104512a638f84d885cb11d4172448384f219fc222c769104d0fb609b841b263d0fa6055813301c9085e1f4875a842b120410a89f9042e039205fc0bb017e008a1f4c7130e222652114c2290896564a10ac04b29b655044ca40f5842a20c407a4217987a265207ac0f5042e2a921ddc6bd21d612749a392ff001a090a138c4a3052208fa127d461093a11cc104950f118e253c1ba845f02560a4210bc8391555085607a8aa501ea20bc54e418389021a8454a80e5009616ec270871b132903d62418215152e093c10b821509fa060c07a84bd097e29c44e1857708e62a1406b8e450e6e290c0bb92dd132d093e10a80f5049e18bc5384217842e093e10a8548842f085410b86b1049e09c41dd8177132d0eee0c18215042e093c358827102fa5634521427181ea1a2c0c184bb098212f42fe8927123a134a127c63101e9085e07a824f13ae18c410b424f81ea085431789e9042f085427e818301ea12f425f8dbf1fca03440b78737150908560c180f50976130440e84ef0d5e0854102868b09da246c10b824f0c5e14a42bc85c50b8605bc3f28133027a1f347f289d107762732127c6af103a0fb4493818301ea275c7f2816f0a5214ec3198a3729fa261210bc4ef0d5e207407a82150d1608141f6888f09da22040c1822f092e085c12783d3130a1f5c5748a372ace28a2127c21509de03d434582050c5e151210ac4ef0d5e03d41f48215135e26d431784a9135e060c25f899b049e36fc49580d1109a09c210ac4f30d220fa427786af09fa060c07a84bb09820ba48588133088a275c31782150b8a25dc3328920888b060c2798691216204cc1f484ef09fa03d425d84c1040e13b448d85c50c5a18bc6bd844489e70fa4279424f830603d426084bd135e266c317824f1fc913ce27786af103a13f40c180f50b6e12ec26084bf0d26313c3b78c4309e618b43178d7b14be3a24a3d44f3830642943e68c4f0ede1abc07a84bb098212f425f85c31236248449284ed121e17f4103854102de3f944ee43e98a7a13bc35784fd030612f425f83e91236244c2be857b01a21e1c6df853913c50fa6277852b01ea1abc27e8183097a12fc1f4892b109a15ec3c384f28a5703d4344862d0c5e1b5c4d78c7314bd0fa627784bd07d113f636e8a6d0b1a29fa254c2070a8908560c180f50976130425e90b108e604cc96e85c51236249427685fb040e1f944e8418381ea120c30a84c1097a12fc5238a510c5e08544c18a5b103a1abc25489d50d7653f451a87e50bf6249c0c1858301f61b544d686810b95060e30a8a4d0c2a296c2418a51042a260c25489d529fa28d407a8a470c5e130425e86af0fca17ec425896b030624ac42684bf0afa1e340688ca7143112a62ab8615149a120c5288a5b148e130425f80d7095113b626084bf103a1abc472421581ea120c30a8a51148e18bc10a892b120e155c2954215890618545288a5b0d5e03d4523862f098212f427685fd13aa05bc0bc86bb09f903d610a861514b608542a985631386120c25d80f50dae193c4cb90a501264ecc2ed85d713d228cc1248137217103d65388483152e1a3c07a89970c9e18e4ac690490fda290c4f48a850fc6) (ReplayFast.packedGroup 6 0x1a142a34663906233f22a3c18f0eae05444188af9117e325c2cc80b50a8e2dc4a87876f111a39246234547816a166423a8e1d0a8e221c4338d0b121e250434c91c7104e198ca7c4843816a0d8c7248eef05e91a9e41c8842831f063c34287570d4e0eec360865910622ca4608875f88b60732353c6850c4f1a1c47845478b3202cc222c1390ebe086c3318661110e2214487891f0a8e233c2e3418f906205443538cc30eae189c0c782d506b2161460883bb1752556c44d888510ce1dbc48f89412b0e3b1436486990f9a19846f184450b8d1f0e41c8cd08d4f20c43ab87c304d623cc3538ad107762b02353c75710621f0c1358897077623143538c18912f1d5c41888f30f86191c5d686a78b321a9c44b48f38f860d6416a80cd11361dbcac38ec50d321f3447948f584ea2b82479cb310b323874433894104521b243308885123e37c409c8e348f87054457681510b32191c2c28bd307762da47d488f30f863b4c66348f390c22234433876f0436561c34c8cc891e320e45d348ef907237b2475c175081e3a522cbc4bf1661161e2c385971ce9239641c8bbc91c320e46c748db9072355a467c76f119d235e35386c8919f1f3476248c58c8e2b4245fc64715f119065a086411c0922b620d93d88fd70d643e1c36119a11ee65d58b6f0f1a2ef23cacbd90f0e2f822c2c2550f2914a62d6858488b70934294418184c2060209fc13f08b507463dc87c2835b06b40e8473588fa1faa1f6c46b07d9018e39a8062899f126426745af8bd616ba455c253207d228e0a880389143019449e489f86e236323ccc2550f31227612591f4913711b478e44c98d0e1322171c48105c5122e243848b09122f82139c47b04e62092295c48f0c8e14aa44bc6c91286219405a83591da52236342886110ca242c4a185470cc61b2243ac7891b3921ce6f48cf290db041c7ab48598c422d6c18b41518eae54a40a84855906221b20a8c18702a116862c785a11ce905463ab847102a21afc42a84b5093a03ac13885a310b121b641c8b4090ab1d5c0a886bf10aa169c1388c2f01d6216642c904690ab1d5c13886bf0b4e054442a8929208e43ac42c48558eae09c435f85a70f2e11c40a88e8f234221b4075849d2b4212ccabf84331cfa21540e6486da08e43ac5eb8403061e1e748cf4859880620d435e48579072309a42ac9711eb9210e4188d14904712649d042eb86e24ddc14b82ea8003000471e876f2c5d206e06c8bc68ebf1a1c3af48118b5a3fa2402c6e323551fae56382648faf16b43ea8765011d1f56020803d0bc91d96033806b2a491af635e80d50ec91af660c80d917c1038e1c4849d0d7a082c12180e3014e182a0e8d41d1e5e3d5c0e88f5e8f9f491c3e192bb0f4e4b023e1c7a10f664af23ddc20d11451e1604187848f37035406c8acc8f2b1aac4468a6e8f0b2fd47c28a5d1ed10ac678882b11e091db67c88f8105623f0216ec2dd191605a20ccc5ad03311d9606b8d048eaf20f43a1c831107236c2386cd5d1ab613346ac46e98b1e16846ce46dd88ee4c62202c4d90e3e1012362c36f06be0dac62246278c8e2ca22d8c8311c090ec61d88e50888b378c09c8b2885cf1a741734279888a09e22cec5df0631161623f866d0b622094127882680bb0b5c02e457f841a50fa2a2c041009607e218ec5df2a820c72297c7770f1e26520d1c1a307c30f8429741a387c215120cdc1a30336008a2a2c421082a2bea297cb070836345a27ec40f18a90ede1329346872319b4a2b430587020ff2149d5150a890a46aac87b51f564a0a0c7c58f031d09c62ce858f0b3236ca132c0b90e19093e3be87da845318fc3238b38844b191c31f8b2a83cb0e149b6419988fa19b42d9839125c202f40b4418f8b3237720c4c5350de21ba43f541718d7a128c97c824303320a420a8c15102e2097c12a883116a905c60a881710d7e098c12a940321dd05c60b8847d25ba089467186c5069e1a8497f9347104a38840a380b919ce025c01181f303de079431380711c0105c60a8826504aa20e4601415182a20eec0b8415182a209941318831162d0546acc959308a6063c0b8847d049e054411486bd0311093ead0834f085d05460a881f783ee2eec1db418984161a849a3950f2a4615543be94f482e305c4132825f10622e520b8cc2f02af097c131812b90622b02015d5230e261a84ac3812b19c64c4c23a92ff02ae00ac912873303e60082015c713005654a4710818902e1015e3718056825756a497f86a10e264d441048475049e561ca918719004236842198499096a0dd401c80cf04e231cc36b8a9902f624e4a5d91432b3e04ac3e280d307f909c6350820907aa29e43c180a10ece2172127c713032f11d471084b5012e063624c8da1086505c63cb830501d6276483c41578072033a054c013000e05a201cc8391062382a015c6a10e2611d4174849d21624d44ad484fd031a00e401584bd01520a4c1388ea50b4e1fb467d81e50ec249ba015c18d02ae1c4c17486a1093a42c427e935113b21e5c0158011013e02ec9cc85a703c605c2015c6a10e2656a40c693130e8613bc24e90b10f2e276423a803905c2008c6e7807100de019401581f306ea50b2015c1b110d20dd492791d9240e3e6491f802b055214ba0c6c7132b521a849a890b1093a11d43ab80bb09660e9c1278433032e)) (q (ReplayFast.packedGroup 6 0x61c3e147eb8fd620c41028b3090a3081442a47eb90621faa3cdc3590f351fae23d818709721dbc3e187eb0f35210e3b7889a8b871fb40198a450fc6170a3f0c5f30fc632a23d5cde70fc635da3cdc2d511351e4e2c788d685630ac415782c920110b2e15b9052835f002c00381ae85671e4c15982b505963e1a159d22105663f4a3c9d2791f4a0adc9064777a17a42a40e18f2e8ee33f04644850f1f691d9e09493ea8eb7001c0b1431b8d320c6a38bc4970fbe33ba175c65b2701096e09b81dd04b60baa29fc42507021c5c3ad94b70e7214fa21dc6b3112d096e12d887885e3004c0038cbe85b70b6c9a2423b91ba214417840df81be1e2c11d88c3281d089e210822685cf1dec173422d887608b23aed4c507f91cde24088688e5317fc8a9823a85e311ac3ae415585e254ac46e41498292055401145c98d424c4caab873681a716ac31885c88197032c06785b101a6151e35c84118b4a15b21d5c6b906b7169436a42f38f362bcc06b8ac485bb14b43c6854681a7034c3948b2881a7024c16e80d305e50c0e41786d881a74ecc0698e2126ba025c24c843281a700ac9d590a5189e1c64049869308ea29e4902948b0142034c1ad830309320dd49ae4303905e1dc216ec09305ba0bce36c882f1582092c56842dd805652a49d58093214a313c1d58e212a521ddc18180970cc636843f682dd2b3e02a43c9937305e620bc5678b3715ee104459742f396822c4457c87e306c20bca1d5d3ab214a313c38c869308ea29e4902878301421d9c069835b105e2bac1d58af686b70d6c5a045478d1220743ef85ab11c620b21adc54715da0d6c57c4771959e2cbc57b8a73161d1ca64178b268df309fc011458990ee175c410435b9662162435a835a85eb0d8c76b82f48bcf22d439482f68b0f5684049454785d22b42227c68f0bcd0c3e22782d914f1038e429942e8197032c06740b78d1a1dc405b8e1d28aa4f12065c5b1019654a418780e3164e2afc57b8b41189e1dbc2a389150b0d151e059868d12162392071c0cb2a521a4c2a386bb1b7e024c07186d28b2f165c3d592488b2f45bc3de91b08a8f151c2cb430f8196429462793ab061e4d7404b84991b421be45a08b0f0b5e1f8459d803328b2339a37cc0cb2a52165c17485468197032c5a086f915ee2bac59383ab87562cba37cc0cb15d62c9c62790a50e321e0c3b58767240a1dbc23a8693016a1be455f88430d1a23da37cc0d32755032e0658597905e2ca2065c69308ea313c90290a50e321e0c3b3876b0df2032c2cb8fff0f461d6c7fd46f9a7560ba4069854715e22b2c59186f915cd151e2a3882f15a1151e417854681a7082424d84b509663a9475680d306a123de443890f11cb397c59745b18b62236e5a088cf90662c5218dc47f105252d418d43a5874a0c6a438c437119e10d2429cc010cb51d061b78ad683cb0b5c24f81e48d8f37ec69d8ece8d5300a47e282c32579196e3a094510695191e4ba8419282d16c641d882f162d137e34684de8b2f02d40598ab28b0f0e6459745478b2e2be2132c26512c50bae47f8e1e84b7196c429425184a22dd409d8ba284a304dc09c8d38840b0814222423f88264f62102c75704a2082c24e8475040a39e4463950f2a464bfc9a395a90e321fc43c1823f0ed6117c1ed85bc840b096c2d388fd040a1a1401c87c3031e1a9470e88671282161c36442058b4e20e447e88a30d4a1a142cc91c7127e2504433891d031e387c1028263276616c2131c83111b5094613182eb0eae151c12888568a8f16642d3803911fa1aa434286c9127e4bc42d386a910ae23dc9d4849311c2191c35342eb91ca098c3ab85a70072543ca9187190f061d9c37892050d4223f434289010d8e169c35f87e9216200cc438854684c723942d388fd0d521a1401585990eae240413186c9127e4bc442b88f71c464ea424980d111c20bac353490190ae09440bb8497155923962d388fd0b32239247fc137172123f631b803891cb1aa401c88570d0a09440bb86c9155a250421c849710ce1d3447248fb82f205dc5f748f98106519a2a9c4390e9910fe2a98b7b02762eba102c2050b56360410d8139087d23ce16c88ce8b8b1eec0b4443f8b8a10fcae9407b87ce01ea477d5a91fce4bfa320c17902ee1f7c5fc45a782ae111641888ee877720e4aad8cc082af166442a87570d7e055c2d3815110620eec06587c311ca3ea41318e1d110e243c222876f1c5e20e46fe4445ab0e408434c87710c821a1470e844510ce37c44a088d6813b106c234809c913f20e441e8b1482af055c42a484395d6387455f457f8afe4e52295c36305e9055e131885702ae054429580b50b321aac3428831113e392442188652766250c11486c8913f20f46364843886e020c44f8f57283e3fd2295c831107a32c20abc1570d56054432385990d0a20c429588e08c8f1f0c24d85990c8e0824a8795230ede1c643c182db099e20c446d8843107232323e1c8310f85191e23a88310966239421288db0c8e389a467c49f27dd231641e8c02917f25d444fc417282d225e48990a6911b109444f435b86b60b54249852d0f1655da42bc83110ad198e97f84730412126426787bb2729096e12d818f906223920abc18f0eae198c1dd81568cc7063c44688310cc52236131818e8cc709545684547905646a20c7c18f0cc6) (q (ReplayFast.packedGroup 6 0x85488b806f00e201948ee92391da23b5490492411f3600b6154802c888b0794a7e85eb0fda0ba43cc803325fe0f441bb8aa307aa0fc69dc907d03c603e47cd43d1a5fe051c9a395570d2a17ac35d838b041214bc05c85350cfe16d43e3952286ff00e46c2431586be121c1298e831cb5098e1b9904083cb079413180cf1066122c24092fb015634545f0836f04a61de4682426383ca20cc0f280cf04c620ec613426389024bec25380d506be094ca8794cd1dc9079613181e5062a033c193c69f21625634639873301d607c42f587ed0fbe2b4c019431584c6079406794a9028e053c9d58ce30716313c852958d051603ac2e4959f1c42025c14e893903de380417a8631105e342217ac2f5105e18c460d42f581aa04fc41786311901098e13181e484e320bc6014263aaae4d1c97f950f07165334a9185eb2b3e53944178cf11b4631ac3ef863106ba106412fd25103e648c20f2c1e504be4d4c34f90b119c60e2c2f580cf214a5634639873302f603ac35e87ed2b3e50bc31a82630b2216346ec42639bfa167c6e3425f83ca4bac3c98c0519e603546d8837701d61e5c3bb907884ab035439441e583ca543ca918ce3071603ac35e8797244a543c9a3847325fe4b74a91828b19c63884acf8097053a07bc0f9813f188e320c318832683cb367caab81e4819f00e406741e581d61ab46028cf31b4a36646d886bd0f2e081c3bb85ab0d1214b43618e6324fd055e340815680b70b5c23b88d300b60c52066c1e5019908a61b78c8c839b2f140418462831f09d47b64173818605cc3c08a4882af33c43c38cec819b11dc213822902920e0498881910df100e635f820d02ae00e423788571186063c12f94730199055e355803927660954066834f0856063c0e687c310a60a8c4518271088a1a9c1f88156839b168401c8255019a0d3c0c781cd06c61aac4ab84c901ae00e49d986830dd1055e43a8484807300e4131412b82ee350c628875723de23e201cc6bf041a20e401c8851030e1f0c0e68275071604ac0c7873718e6055c014412b88ea00e442882f5039900e601c934701560dfc3e192eb2a52231c13886a7039a04ac42b437f88ea00e496e87a7268e02ac97f81332a1e1dbc1bf849b26be13040e6437f88d20b7c01c93470156543c3b784750d3a1a9c24e82d506b2215c17b932914dd00e601c825f031d00e60c7803908ea073417a844506fe54a43e1437f803e22144658887117202cc295876f1d8a1f3439742f58972061c3b787c301620bd4ace4039831e1a1c23a86a70f361114138801f1102219c97888d1128229bc42b8c2f20e600e496e83ff13221a943d381cd00661b241bf848d051e0f423cdc4b9030e1dbc3cd87c28b972ec42f88f3f22120adc881446384ea3d42200c40108c513de27b85ca8c6b426481c85f9211916161b0836906da30a211ac0d7023f047c9698234843f4b9410f44858c6a16121e8c5f107a1118e23184848f4f238441a90588f43567c98543f7889a0fda12dc41b04b51e663ef87e31ac91e5617082408e8720f43a18bde8eef1a04434472184ea1c820a4c42702911a664e987768a7f11bc29f43a588b20e9211fc259047d162634c85888f27376c43942798cea09e21f8c59b07e11dce345885a8eaf09347f5420d8eae2c920f2c20d03c90176105805c8ebf1a9c66d402d8a0e00b213cc66f04f10fc612583f08e8720f43ca472f883209d41b18c068e430d8c20c8ee08d8f112c45246c18e8a541234ec37509691a1623383670e5d13de3ef87e3171108ee1bf8407047505261c08191029208a610788f2840b11649bf40cd840a08a41c580cd09ee223444f44f78452081427b88a2840b08a40c382048ca70a6418243a3892e123c588422990a21d5c34e847b104a12e43b7838b019a194c1a9849b09660e9c1d1822905a6117c18f81cc8d0720d473a46538716033463d875685cf1b7c37082e688934f6c224463f86d230da31bc7df18bd13263a184c88c4f37ec3638d3b0ee64bca2d3c50d255116661b38c348b1f37bc09c8baa89ef17ac3f68b4700650eee1c0846f066e26ea17dc6a102622652135d24d04d61e843d392c884d74b443d992ca8453063c44d87c282af163c73a415182fa3402066c0cd10a904ae1ae8798819b1d5c23784f7019a1a9c095875702a217ac0d4817701d6035481841518a864ecc2f586bf0ca606a431b90f902f220e45fb414385f61c82066c03902861a9c09580cd276620c40a8868504d633242cc863f0b090336418853702ae0d3c0a880cc8287231412a8143118a1a0c353815104520d3c31388f10d5638244478867077508a6a11846f10a612e416a83591086063a0a1c8c502861a9a112c359281d050e12a85a710a64ecc06a835909261aac70488931182503c42a81430f261b043af4143844a050c11447938d563824978893f0b0a1e4c3d48e74918b04ac42b40cd97a603345aa483d907a1e343c58c26907b20f460c40cd819a306241ec789182d1ba631f8df08d071a9c0958839118a20f49d98da30d0618fc374858490eb1a1c3418bb28fd7459c9df412b82561a9a3a1d3552b3904ae09582628d031e3443a42778fbe1a02095c12b107a520c3a1412b8fd61d5c13b812b118712741d34277840a09dc0c748978fc635fa434c78b1b3d09de97582768fd71fac42880cd10a7) (ReplayFast.packedGroup 6 0x12165b3882f16d108de35b8497276a08da234c49b26b9118e0a49310844311b411082f68247048c9718218888b42dc7ab85c1103d105638e8443288d0fd64048f631ffa03c482643f182ee05e45fb43eba99e529a1ecc7ed1f4d0ba617480ce87af4bac55b43578ffe00ca10fc0b30d1a166c10f41d183a21f3c3d687bf25a90c56226939283e3127c3f3865282570e049768499084a1f9c1fa829906e902361ab808d17d6082c35d869303e234a40498fe51b7e4294627856d14ca516430580a70f1e153429a408d811a2dfc1258d5702560c5201cc03907b1032e01c80ca87a300e439e4387807235b21bfc03916690dde01c8b0086bf00e46a443578072354a1a7c039167d0cb601c8abc861f00e458e42fb80722b7217ac03916f90b8601c8dd6851f00e46e1412b9aae00e40468b7f1aa6125c0958b03065a353c147868f0c9e1b4c36b86731a86399c447886705f604cc2f282e1193e11c4a9482f485c300e46a98e1d1a7a1564627428f9a960a3c1708cdc851f02345bf832d1a9e04ac581844701aa223c449889110ce230446a8961193e11c496e8c511a360a3c1ae817d0fca0f5a170cd4b011a2dfc34584972a52327c170830f11010cb601c8d5302562c0c193c6b90c9a2992095c497011a2dfc6a18e67111e219c48582fb026604e46a5812b007216b46a9864b0d72313c3b791071022160c2658c391a7a1a34a9e412b9a9e18f409542fb9d1a34f40c38c9f034b11b40d2408d9a8600e46ab8497011a2c0c17d8d5301ae399c449889110ca06541938315275652a40558133023604642c183530dae025c31683ff03c10c9e0468b030106314218ac8331a510c4e2aa857e811b023400d8d4e811b00e40468d52861f4bc47338d4285f700e46a98695049a2c0c17d951f1a9d0bee126801b16050bd696e8cdd14e6346a170c24b2ab50b761218aae85ab18cc9fc428b96aa0974602426f9d925302136c64511d5097e124821a84ab136c73580411e1908b623388830de908968b0886d1fe9085605385d28283112c0a0420d8d2a392a103d2df27064e8c54f81f883e320cc6ab41e5a4061bcc01941918d2a006ca8f802a8317006c015808d0419054e2ad8e6a829f00e473041099f1648a4084900c81b300e463440bf803600ac067808d8c9a1ae49b0401b869e006c06780d9029e023400d84bd017e081c0a78833029e094c2449347015602fc6ab836f0ef23512046c14f017e033c00d872b2aae0854046414f817e0792046c20704a616944198d4d1a7e355c0468d36828f1aec27040bf819e006c06c80cf0d2a053c2f581470fda033c00d80bf02a64bfc9a395232a1e567c61e8217085e062a0a9c8b7105e054a0c5c4070fc6499c93e8033102649dc0f883d30a3e3e9a0a9c8b7107635920a7c1530c9e477c36b86d30ce6179437f9424828f006c067849f0d2a0824240955725fe56a4a91950f028e1c643ed838727420b5c16c830f00461ccc8a1819081b352a40a3814f0936338c62790a52ac654a491289390e6502fe25e85fc805b20cc613401b817e375400d802d0316338c66c82e917aa563466980d90e51062e00d80bf1baa00b466a883319bd036606b8cd6805b02fc016801b2b1637541748ce301b2062c05f90a5189e338c1748dd5064e48920c5c0bf1baa00b467190a52b3e4eac627828b2b1652a41748e21053a025c07581ef03e60bd470040d997da353412a8d1c805b089406c835f005a17ac05f94fd00361fb46ea92ff2aae4d1c1bb818b0fbe08b4269809f01d20bec0379231078e107c624422d87e200ca0c5cd4d1a3a18c43f1840b04bd00b6112835f017e09b406c83eb0d76258c05c879500de0194038818b00264dbc975847d0bd653f400d87ed0d2a375410481b10a5e060c9d785350cfe16d43e383cd1d220c4c116881d0fbe3e6c904924124723b448ee802d222d08b668e8d571a8a1f8c3c5925c844b02fc00d8dd503cb34ac4178d2881b302fc6ea801b0bd603640f29557268e548ca8780ab2b3e1dbca72820704a6396c44788b506ae00cc3ef8ca083cb02fc6ea801b03ca081e4198bec83cb0d7c06a825301d6388482040d99baa2f9469580d50fbe036464c835905aa09bc69140d99baa555c6928be509261ac410392eb1a420b7469140bf803602fc1a7875e817f00e400d80bf044a17ac8d9837f069e00e46aa86af1a8203640f242258072566c98680d10cd61a8c9898d551a821f7c24a81e58f1a20b44b688c1109a08941cc88cd193902fe00d81e5017e0d3c17041e58036562c0f2834f0072197a05fc039017e338c1a78d48817f07941a780391a322fa46b080bf0fc608b418a42e18072346412a8be883cb00e41a78d26817f00e444440bb80720cb202bd3b90486112c756401b83ca033c174801b00ae20cc41d8d1480af33cc4178cf08037033c170835f03ca53f42f587ed05d21aec1c5821125fe555c9a395a9028e015c97580bf01761e5c1bb821503161e54037807100ca0bec1e3883300350bee17494fd085d006e2f587ed0716006c6b8959f261637e202bc1e525fe051c9a3955709021a5435d85eb04120f441ea8a792772028c33f82fb00ae16d200dc5931afe10543c5801a85c3079406794fd05d21e642f587ed0d760e2c0d892ff2aae4d1cad48445028e02ec97580bf05c21e5439b83771546)))) (q (q (ReplayFast.packedGroup 6 0x33e21afc05905d2302c6dd8dd9088e224c42683991b890d5602c82e9181636ec0678dd9275602ac1a9853d1b89016602c882f0d2a0eac031434d9066372219bc42d1ead0b8619b9334813b0de407a837a80c3033c11783d328b21a1c29b809d2b1a032c41780610d6e125c11783d3051e0b844488895032a25bc6e887df02ee18f441688f9185a54a44c342e1845e0f4c077d21701de3702147d459019d02764198d3280c3033c41980610a6e08bc1e984111c3a2214465846d051e223c24b809d01960b84ac683270d0d0b8644e8d90813b4ecc208822f07a603bca2c87131a62429409b87cd013a31c2030c28f111e14dc030428f85be08bc1e988671c3a1044170822f07a614dc1ea828f0b46395c75342e18a6e08bc1e988671c3a104417094a9214a176ca8842e1845e0f4c4338e1d0822057c41988c9116a347c05a95230f9a1cbc6304061890208bc1e994d502de1a6c1049557019603bc9a7802b070e1ae42d680610fce120a11fc6090ca9089e2cd84de843b34b45748db4843304cca54834c80c7374c1af8b2100c610441bf8d9506ee0e6c2338227043a08646de8187016232f2113c4b91a6e0e6c1708227181a18f44428195047e0d540b79481070d12e61cd82e10d26119c23d93b3104a37343e6868b26fa36021cdc13702720e6a113c22709c204dc1cdcdcd276634da1bfc0630822374c1af8b210c7a0ddc170839b1a6e04dc235841b06fe30340bb88bb115a110443d88c90bea42921cdc3770a861a1a1bbc35f1642018c12b841086bf0d7c1bf83d306ed0dfe04982e086ef5634343435f89723762031cdd300362c841af80630d0d0d7e1e9826105d23652031c2e10d2a0f0c1af8d9505d242c4ac58dd3164218f4606817702660f4c63b80950846020c47c88bb1e7a21e4249940500ea01cc9788f5b1ea61d5c031435f85c2374c240804f181a0d7c00d8b2086bf377c113432d8d720e6a17acf890be23d0201cc039065a0ddc09e837e807300e41af82f48a7718a45b14411974220bc5cf43878d4a35641c3841107a60ba45c18257161230bc04944118bd22e0c3528d59070e313c3b786ab030e54a46b78d670822338434680b30b3614ec5f846ab9ade17a45c18ca301621a946ac83871ae20da46b486a717e221243bc45e98d4a35641c38d7105d24eac5f88849015617a46518d6f06d21de46b445e9870e1a946ac93ab01560ba45f88d71030e54a46b78d670bd23382353c6bb04161a4c7f280932786313c36a824f0a9a1042352c8331ae11a6626e902309b51a1e3f680330aef15dc3ef87e31ae114ee1b0853a8c8341dca8f414f830e032a06cc14f01b118c620d808c8b7f04dc05890b50b7e3fca2ffc4591a0d17f63208b468b4f17f42ff85a70c623eda341cb53176a25942c9468183763ce2337c6e321650b6e1a382db06951996929879f24a9197e0468bc904ea2f42329c49f0eb918a616f863301622e5a2f1c5e30c5118de3228dcc8bc7178c0258eb48277023409b813a8c6b1ebc3d18fd884b343740e38fbc849f1b34305422d84b208b2101c825104e080c127412f8c96187c097952486bf04e41af4633816602d424243e38ef60f8a165c2cb1e4e41bc154906085970b2c78d82ab1e310b2e16182ca856f0adc90a82a923d10ade16182b7238518c62ff850b1f91186e0148e030efe3e022ffc5fd0b4e14842848fb88b4f149429185a68bfb1dc464485270a224a8a294cc4518fa1e3464641578a52055c6d845c9a3523d940e190fe8b8319b436844fd884213f22d7c5d90ecd0ea61d4926c8a8f17b42f791348923112c87842918a8e0a443da84908b5743f47b181b5217d16860bb8daa8aff18bc0ecc7e30c6d06e64e981b8839f076487c41b98d3206e40da81cf21f106e67af81b91e790f3638f83cc8adb20bc6024561905e2e522a3c2910a8e14642808fb88a8f3ebc28692868a53055c3bb8cf2862719bc4a34035806a55b211dc5291bca0c4c6f6856d1b2e08ec2d785431ae908ee2b08c0f0476093406545298a8e5912189c56d1b2e08ec0659645062605bc7f28c0f02ee05d46f28d750d72126434990a52b0e1c642bf864b094a1f6ca9485290f8a1f24315949107f915feb22856d1b2e0c4c0b7823b01963f9460781770e063792189c08d1bda08ec06596450ac2303c24b8313174e04dc235824929aa223c4338d811bc251646f2857b883622ea189c56d1b2e5914a5481331bda15846078497011a08ec065841b0626379412688ba862759142b68d9727561a4cac3823b0d7251641894561ac8a104635d84108aab158498d423b8af608ec046846f0aaa4b746ba45558aaa59146f685af064e37922aad645047602346ea8555174d08ee2b6964504761ae4326857f26c22e9a2bfcd97047630bc607824b2c8a08ec2bf8d750cca51646f0423b9b2e16846f285c1181e0ba45d3823b0b5637822e0d3251d62236449685ff1bc2338c1258ba68b572e64b2245a1ab1a35d22bfc56d2b1a365a2bdcd970adb20cc6f64555885611bc1259073181d138609c82268277023409d8bb282d316b42d9816889a7150c04644c989320e0423786932b0e4bb418f93bd06e913063498e70897b1e243c58d7e84ef09dc3cc8daa897320eca9644959faa071c873448d8e9e1d44638448b8fbe15ea0c4c61b031219fa243c94f08bd) (ReplayFast.packedGroup 6 0x7a406783912a3d161e06786912a3e07d40f4818b0b0e1c4c1c485ae8b8f094c12584cd06da2d622d7c7612656149ca208463081a2d7c12e8c6a8b4f0d8c2424587871207d4067932b031616842c385a70e264e8c1a68527203603cc84745a78d22547a2d0cbfd04ba2d2a2cfc463081a2f222cdc25d17fd165691b923d0a06492a2c6d2350a1e48ca2c3c18b0b03061c76f4389819e07a49dc8389284d15ee2bd84b906c230ea2bdc4b918d50e260f480cf0d76090c251838927711476337934080b3147402c45778ea6016228fc51f00b1146e28d8058810f021c02c4081810201622b8c59500b1152632180588a8f167c02c45198a32016228bc51700b1148e29180588a7b18ec02c45278c720162289c51300b1144628880588a1f143c02c450d8a1a0162285c50b00b1142628480588a0f141c02c45058a0a0162281c50300b11406280805889d713ac02c44e989d20162273c4e700b1149629380588a43149402c44878a420162231c75500b108d635a823482fb121c0be41bf837e1722213c42708c514ee12e8684825f1ae40974537836222fa1d2c44d074909e633e82788a2b079c2d74273870e09ca27ec71527a9130626080ce883b0e1c6f54409883a104c2048c4889cb004c3ad44e18a2a016226fc4df1ec2467407e904a89bf137c84a80f91f81137e08993ec8117209c045882089a3561c38944cd9726092c60144c397f6092c5c544878a8e44ac2fc92ce83cb07949db43a385ae11c424d845e82fb449495485f12561047608e881b1781047606a80d7187d0216042805881bf4eac06580df0aba313a06fc0df105e0e8c06f811d07860ba456784c3005606a43f2817d0fda44a21d1c0590b1a2cba06fc0df16620cf62c6805881bf04741e182e915a20e8c06592eb15da1a5423994a90412313c8528c732aa216f45a08b31005606a41b480d702fa037c88a903915f20cf4243411d89a22c4424c811d099a032c2c892eb15da0e9c39b8c73160a23d401444d1905e0472266c11d105e2cc208ecb2f05d2047456744c98b02016208ec05901964bac9d580ab295208242c680d7012a2bac5878adf0ec20d8c3aa80871f2a3c9c08e8375001a218c1dd88af0e422c0a0e8c1d10f9e19943e787a50f62495a12fc74900ee1ae49b341098212097c59e44b986d60db41ae8cf089074b2c8d2912b2552426c73292ce8903209c3698bbf20c9104610081ad019506fe20881d5037e3d32208d12f03763f32206c74f00b10fb6acf938087370e6c5ca43d38e8605dc4ec43cd907620bc2d08c0487574efc10c439b827236921ccc423084231aa1cbd2e7079a13721c3c693019d0dfe31085df0a962e921bbcdf900b10d7e38d93d4869b139402c430f8c7a22b2148ce1f026e3b3212fc115020e404a10ec8470631086610c8423083e1034583421989fa2b52044c08900b107362d3805882bf0a4402c412b8c4e0162077c4cd00b1024e30186610c01018e324805980b20d32030c571232d016602c8411039a018403180610d4e0f4a031c257061d018606786a7019e04ac077954902be01840c380630b4a441a030c0590822024caa480cf189e1dbc030821908da02c4aad85490cb24f4c4594219ab0632ea0afc0cf01de024c0e680590822086474681a502be0872030c0cf01de024c0e680590822018410c81a504be057e0c38cb515d2326a030c12b01de552402c841102be097c09b8d3700c234b212fc09300b2104474681a519ea54a4659406380b21044031849700c234b46db8233826e15ea0afc12b01de552404980590822061c0af8063092e08cc09b882f1a6908ce02c8411034a326c2bd8cb682bf033c0c38c4f0d26024c02c84110d72192c2d69107187215342f28ba502660c7c0d28c2c8257073459081cd02bd03be07795490126073402c8411046604ac6e6813902c23a3465e81871b7908ce02c841101962c640c3896115c904ae24b86b7019e42943e98c4f0126016420882330272058412f871704da0e1c1af818707c604ac65b435f819e016429d9529099220bc63a4233905e372a077c543051e1a1a049c0cf012603bc3538be7019e03bc35381cd159222140ca805908224ecc60481390c8a52145e240ef819e42943e68885123e220497881cd00b2104411993b306be2c846e6863702721a2c2e38661275203ba1afc23311024bc40e6882f0a860e1c9a78b1e8467024c69b882f0119089e1b0822681df150c1c3409386be221446580cf039a016420890a500c61f340778093070e15dcaa3840707da08cc58d40ef86be018c0e6815f06be033c03185872a8e220497880ee86bf033c0e6838b051e0864442819506be20bc58f8dcb083619140f084d11d950d7e06781cd071608644428195164218dc2688c7686ab02cc75441cd819e0c9cac681cd07a61a1a0e6c093019d01661a6847306aa4b7402c950c82bf20bc58f4059819e016434f81cd18e6554436b815f0ca907360e6834d06aa126406794a902660ba41e98473092e0d7c015895911750d7e067870700b1073606780590e0e018a0afc34d05d2057c5f3805925d62f341e98095072e07321aac059069a033c17483d30e0e1a1a02cc05907a60ba41a6c34d2a8501661aa834d00b2364a1aac2e9019e11cc34a805918160d541af82df1d5a3deca5f8cf886bf016465d835f2a52)) (q (ReplayFast.packedGroup 6 0x13449ae8097093605442778efd0f023b22083c0bf027a042c08880cf06a600040aa806500de01b403881ff08562a7c23481071e0a3bfc78585ef0aea44dc78182a51df226443178f148aeb3c2c2878f1088d301c40378065000e502c764847101d61314062933d27820a2499381cc83b30764812901d0a0640620ecc1d9202e141480d41d98a1e146c80a413d819e0c9c234813d03b215d2234c0cf064e1fb209ec35308d10006067800106a6025c32681f3027a0004214857506a6264423481d88aeb0d4c04b899126ba5634019849b0cad07ce00d802a827b00041a9813d03ea025a09ec117021603fc08880010c9a193c0aa83530ec216747888fc1012e0ffc21481f308563cdc09e87b70aea3f4a09ed3d7011a04f4341459d8b3e118c206824b16bd133626682530b3916668ce851f2309051e0a385988b43011c2ad93fe8b333d647b085051eb5000602d80008b0b2d641ae8b6a8297312c1b7808c8003033c18b864d0c9e0d4c2c2869308fe15ec16b8da70296000424f82028b0b15ec32680cd02950b662d082530b09031616c82d7018916161258b8c89f71f2c3f4435b86a62a8ca138bbb2715041e1ad8f5f020e3fe21adc11102163c3a0aac15509f62a8c06786bb0d26061c1ad457b8d8a15ea27dc15509f60d662c28359192a0d8c622435986b20d7461a44fb893a0d4c70841d98b8600cc1ae81d882ab0554067442f8fc61f7c6c74317862e0dac1b68363195d0c5e18b836906de30aa18bc59918d509fe6358c650f0e31b20aac4a32b2653f40aa805b02950556251835326b9052e38987ed006609dc1b581d8828f051c8c485072325051e289851f2305038613b825d09ed016e02d818b0b5d016e0c5857b022e042c07f83530b0e033c4738ca7264603840a38713029610bc6358b931b3a0d8c3568caf05ae016c23b827f01820c5c11d876f0d1a14b40aa8e5e885f4c8c3898147194e03844738117021603fc1a9836906da31945ac8c2b0d5a0b5c02d847704fe030418b8c630ede1a349e2852d02ab2424489834d0af9052e2c380cf29fa17041b68b59189610bc2bd93230e26033c65380e111ce042c0aa84fb0c9e052c10094c10a4e1d8420690248b8315ec2c393230e26033ca7e8ca701c2239c085808d18d62e4c217815509f6193c0a582012982118c2938761204916be1b7836b04ba2d7a2c3c5c70b0e0dbc2cec25d16a5161e2e384cd0abf0db45e144fb89f60dbc1b58c8089f7368c1b68c66836b441c2e086b90abe310a06dc0db23aa06d47b585250a46144402c91d7005247448e794dd295e400c078905487271ae43b241b5819e036c8ea81b523a2143c8eb8503239e0e4c27e86970a1200a42a58bbf0e2a3a8425b84d10bda4d048ee44b78d722e920dac4fb01b6475439d874523ae20048ee40e981d603a40368fe481b71d848eb81b5096e00a4285852101b512de2c391cf096e06d43b091d70ab6400c89d81051ed607d48a24587836a1d848eb851f0a0a036e7b591d103ea036a25bc1b5096e3dac0fa876123ae161c8e7850523a2036e06d91e28b0f06d425b8f6b03ea47343b091d7289e203c8ed44b78ec2475c289851f23a2473cb1991db0ec2475c3fb84b6836b1d848eb85af1ed6144c8e8859d0b5e1d848eb8f6b0a4200a428f91cf036a156c2c341b58ec2475c2d78f6b0a3e473c06594f7036916be3b091d70b5e473ca27880723b516be3b091d70a0a474406d91dd0ec21fec8eb459d961644122c3d003020a44ea0dac1b52189152600394c8896f383c8ee448d905e20ec6cc42a18aee0a82241c4230ec2118c0448fa2890320549404233849208ca1d4cd6302ea300a1c6c38d075249a42fc9276875317bc1d441c39eae45ec0e190f2854302247ea41a7921a323c0d3410180520a84080811301fa40f2080cf5102023c6217dc087010a0bea192c151012907be60d882f183907a6125811a82a307d40f480cf0b5e09bc06781e91fca10a40fa899102a207ba18ec48d08c632120f7c26f03ea033c18e8991085607bc0f48761274605f434894a91fca1344995877508ea429436b8481177e567c2cd8791090615246ff882f27ad05462068463190a149c2cf840d08c6054462e431d83ea0a06a8880ce84df1d840fa80cf0dae09bc2c385e9274601040f481f5177e509c2d2914b0e2618042ad81e50ce60c9489f831d06f20c642ce8679050212da18ec04105ae0d44225849f09220c743f784b6864b0dec2ee8325279630ac301cc35106e30da300c0cf03ea1bec2d245e98bd2161c13781f52746166e2cd9193234a140c8c445e98b0e09bc0f481f50bd24e8c28e81e48bd3161c389459b8b36143c28d91828b37464428291868b0f033c0f481f50723547c336839128a6188a2a9d3a32321046e05980d70b16046c42f886125e2219c261c5531ccd0e263008b4284df161c1c4818b03ea07bc13785e9143a180c3b086210c4e130c077824b0b35130e12e84c28c4f434c10990188c43188494a862701de130c1298b488c4f2e3c1298b4c8c4318842a48b4c8c4315241298b8e8c07062c1c485f58bea118c125860184a62d622fac4630be917a606781f503de1a3ca5280cf0d1e161c0fa81ef008251f42f445f5978609745a145e98d1e47fa2f2d1f723d2140c8f245c98dae033a2d7c6b90b5e514c32045af83ea) (q (ReplayFast.packedGroup 6 0x3f2a13ecfbb0a4a4aaa13acfbd0a3e4a2a133cfd325921444957425584a23f2c7d8851b1fa5094612892970a4a4a62128c51f00b24b22112c5190a464a5a0fbd2b12536141c7eb41e197c615fc77941cb8fda00cc4f7857e834b10bc33441358a263d72056c6e109aa14d201cc5ab0072071c0d98f4a80731a0485740258b323d72002c00504a202142b88255097618ca002ca1d00fe02140028f61036200e40e58fc90d9a13e2002c4d90e3e06c401c800518861b344104005810a136438f86df09b600940038a1d1cd6310c39182512702064c0e58fcf1ee63f2c7878fb704ce0e54177821316ee2de413e84e7026a2264056800483273d7c2878f5a83033d840fb8f5e8297052c0c091890a02464a0c0c5170a16460a0bed17722ea14148be4171832a0c3a049c34d0a7a024a0a7c08503bd052e8c791850a0a467209ec34d2545045e41780c0822b0304417810d8182233c06780df021a044606c86d8821b236c06080cf01be2afc06c8acf165e053c90b8aeb111e02c443388b512c22cdc8528c4f0fb21dbc046852b15bd036635380ce81870b5c24f870b0b89011604a804481832d0405d883b162d02ee598814f15da02ec5688b41069e037c560846d049602c41b487790e3a110c2f3886081771a9c1a7405d8b2a1634282851b2475016e1b2827501b500ee29686b301ae540490b401f862e016c1b580cf0af603d406080cf0af60d4c00f869300ba11fc086401f8ede016c1b6836b0af600ec105800d0f021c2c11d808d003e221c061817c80b7033c02d857b007600341a980bb062e03d45ac820b0d26017423f870b18962ba4443890f01b204361d2882881b30b5c105870b1b4e0362083c08503c10366631876f06aa319205dc3670c0615ec105800d0e16033c2bd80f506de02ec02d803b16be0234209869300ba11fc1be957d0ce102ee0aa80ba80b7033c02d836306d600ec00684a102aa03646558ae32766020c1c18c990a6e10dc083848481b315ec07a82d700b60db41b5803b001a0554105847f0e1602ec06c8871073202340418107826e111202dc57b00760034250815504160d4c067805b18ce2b5c1c18b59020e0b5c02e870b0636369c6358c6d02961df4631846b11be1d34068888102fa09fc21d410798564ecc29b814b026e02140318ecd034903be32293f88077055400680ef07a22a8c2bc81810b0a095c01d40ef819e055405d826104ae036618b80f50181030e487835481832d641b68b92817702ec1b5836d162902ee3a08ade80772b5c1ae8aee801b00ec08681930176032c042800d01860302063c0851eb9030e01d8434818304447ab400d807610d4060803b0176032c0428193021a3d5c07f82ad049a3c7c18b857b020e1aec04f80cb010a3d5c12b8261094603d416e80c70b422e2c4be800d1f3a1044077864b171d03062d180bb8326043401d80c105f603641eb80bb066d03060c9810d007610d406080c30223044408b8f9e818745e408a8f56818300ec21a8193021a0d4c112831701864bac365803b086a1d842bd869103260434060855b0a9e04f425181710acd04f609e8aaf208653bc0a340c3807610d43b0857b062e1a440c9810d06a60eb41e580c30ab6153c2ae83a500ba2abc2cd8e8719d2185c07143cb86a608921d6c3ad062d089611282ad8222042c784419380760862086c03b0129041e0c9836f06d62f2201dc10d020e00ec0aa932b06a639ea086c03b020e0432114cf0f090e3c42086c353021907de28d8f58820f1694083806f830e0c5a022c761028d00ee083818b02aa00ec022860e80db20bc635405b906608a2022c03b02aa0cac01d815528224fec0388045020e062c02d85a10b0e47b40a34045820e05540c5805b0aba00eca0593fb002603ac16b806d00de0d4c363880319ca114c1d68da71dee01140fb405b80760554000941127f601c43b081cc8077033c083818b0002055402d81510076024476483cb027a0ab21c9c5270e250ab603380690726424c836908120760cf4156439380d613bc03380690abe40e484685030bde4214389839309f9157e284833d206e41ac83f82ad855a0f1462b44ef89de157c84a85092121157e243850f211913be849908f0a16426a1e5c03b012201ac03483530ab615ec09e834b23da0a961529087211e141484d42a5854a420c28d9090854b140c287908880b7016c0838155027b04f40be80d70327157c601417d98ca0db46ce413d86de0dac63e80d71791016e083818b0002016c08a8353062e15ec09e909300b214442929085211a524c84a413d827a05f4843851f0ec2426a0bec0590a4a1d84844405b80b63c5a09ec2d70ab62164764844b0795016e02d8107800205541a9813d022203fc08580bf020e064c152817d08d3054401d8ee2854b0a9477e4193820e000482e815527f602fc09e810b02224cac2344107817e04f4085811102aa041c0c993fb288611a63b0859d1e21064e08380bf032604f2152c151012d064e07f811102aa510c0bec7610b3a3c9a083c0bf06a6004c003810702fa55140b5417d817e04f408b810b01fe044406780010d1e05f40358e151dfa3c8c7928ec90a9e157425b852709a105f600080cf0d1e02fc09e810b01fe04440aa81930fda0a940be80671e4a3c842f68f2a82fb1d842ce817c8327064c77c42a586a6) (ReplayFast.packedGroup 6 0x4884850832925a910460d18191081303d40bd43cba4be146c93440c98d6a032214ac4ff114e0a521dbc3cb090e0eda1e5c3cb0a12138494343cb87964a3a1f0d0d721a2141487043d787ae140c28d90d887af434c28790ce87ab0da465843d1a4c6143c92f43cb8a064a8a1dbc2b90a1e146c94143b18b2208ea107c0f5041e4cba1aac35512122444978888b09850e9e0d185d0858f536c1cb42b985724a34942850b25290ae615c92a10a0a4ad215cc5010a2e4aa2067c2b9058e1792053c0a7019d0e769ad80ce872f416c06741b5836a033a1c8c391019d0e3677c80ce870b12dc067436b8e02033a074c0e9019d097e12f80ce81bf037c0674363889e033a1a7d53f019d093e12780ce866b1a64067432d8bc6033a193c32d019d0c56aa880ce862714e406742ed8626033a171d51f019d013e02780ce84fb2994067427793e2033a132d049019d096e17680ce848b329c06742399d6a033a115d4a9019d088e7f280ce842f4294067420d9b7e033a0ebcb99019d0756b1180ce83a7313c06741cf894a033a0e4d4fd019d070e9dc80ce83471ae4067419f8d96033a0ccc64b019d065e32780ce83231934067418d8d1e033a0c4c6bb019d060e36a80ce82f71b4c06741698d9e033a0aec6cd019d053634a80ce81eb1a4406740c3818648d428f8f928187149428d8f8c80e701cc0618fc70a2e3f5a061c51f0a324afa03bc6df299101ce94d8fb30a424a4a034c50b0a263f1a008c47707621072007c0cf0d2a11f497080cf00ee003ca9480bf01ea10dc039806929a60042034c47d05ae127c3dd8069076d01ce03b8069019e02fc23e869504561cd432a4069a5d6033c05f9529001e0a5c0d1842d00d201cc03b871301ea05740654077819e11f434a92e1019e003c05f80c3000e01dc03980a902d2192c31140c3819e099400780bf08fa082400580130b66053409480c3019e1ae43a387490c55030e061949482e703ec33f415d810a3d5c7a1826111f5056e8bd90f30bde45da035c06b206500460d1817a801f003c05f8094801f003c00880bf0dc90046067800f02ba02fc23e86b90c9614bc0ad819911de0b8c315400f819e057405f800f2a5210c40d1817301ea00440bdc71303521fb41c640118ec2033c35c80bf0d2a082409581830c3e3be40c480112601057605f800f2a5210c40d1817302ba063410b817a831b057405f843103461cec0bdc5a504b50576067847d030605741cb415b819e54fc54c959e825f1784095400fab5202fc97f9529086e388400740b985ae5484998400f819e11f434a822b0172082416b849f274202fc1a48347001e0fe41f9838501860e74038812f29f50126292923c80871eec0b1804900860c5208cc63d21f103ee038938480f301e40ea899e80f301e40e181c1039d028608c950f268e03ec06781910142157436b815b2b1e0e9c219956282b74bfc3508473104a176c0678191268e543c38c82090a86126433187db02f61a7422c8335129e1f1417040a1a68e0464350847304120f5453c8a9b0142056c24c956310ba1a720adc0fb25fe4d1c08c86a108e629e40508825041216f4ac7845e81f7033c0c880fa823302fc0cb40fb812e06349ae40c9867a08e205ec085049a24da055c525090e3e42051cf95248a148c925409d813a028c77685251c51028e29184871c5902761a78e2a80db0c9c0674057810a09343ac401f83620b7c2df400d819e03ec63980bd019e007c29c809d0156015c174800d05d208648b04057815602740e4801f041a056c29c847925f61a5406582e9041201b41118057019211940e980a30c1502ae00f853907a1007e0cf80cb268e033c042801e813b0ba404e401f83921aec174801f0156091425091eb04864dc4068816f0c5a0464431819503ae077a122c42d1eae10241f0422395461fc465341ab86c60daa0cfc2e900da0c5c03680cf03564d1c34a8ead0446072406582e9086e01b4174837b033d06ae03680cf00ae072434a86bb01960ba41228ca71c7e013c9708a7906e63a946dc842d03564e5c32581d283af0ba429b40578d2a1aec02b41d383a648ac0ea8f8a83a7074c0eb8f92839307240338fbf127a479a0e4c6bb2772090c032844b2749067e0cf81d303923cc20cfcf8b038e4322036c06d019d02f6174818a80db01b41eb80bf25d6032c13092eb017e032c0418963017202f423e869525c20ba405f86bb079603d402792eb086a08647c5830726e210447d38277033e192c9dc8f4329ee55fc7ce827d1ef9104665c880526822ee2036c0bf25d6032c13082e900da31b21ebc47d009e0ba400643d185d210d21e5c8a11f7e09021d6c5470ae208ea1d2c5f922250e6603182f2814f1a4407480a7013e15aa1cac1eb121a50e21b5c36b25210e0e82d85a886fb185c48c436ba54a141c7e143658fbe1eaa1b1c3630a0214347d84363a51214647dd435d8ae615bc822415982b2174c056c6df015a00449c0434f9dd61484778430f9eb2145c7b0425b861e096c28c85171f450c3e9308f9f0a3e49c212dcf9d0a424992124c519231108ce12481770d6218f4119813708360c3c12d844110f61fd49f243379f961434955431b907615b217dc82f1b3d0b768848f490552443a156d2bb0a323f4a13fc5170a3e3f0a138c271180909f61e7870c84cf099c13e850f0a26))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6a013c0270bae085a013c0270013067c2e685d7031a30e41cb88252baa114400495390cfd009e2eb8197012a06349d98589072e209421b8647061a042200ad3b3086d002e18e81770b3d000e00a8003001606ac013807f01ea51dc0238030804f002c01380390a1a144495b80030356175c1cb4039804e000c00592a502264652018c5690305009e0018fbb00163f0c2848337002a06ac1cb839d0bae1e8200ac00b000600547dd8fc30a163f4a00ac0150a4214349574015a576144c952400b800656e4013876104ce09d401880150016032a00ac0150ab600e4082901e8073144c0829028805305740cf94f7009617642ad854b131219fc3718029025a06442da4031802a05740cf95b90362071c01894f70bb2156c2a580290cfd00568ca8513235d002e0ae819f0322065c26c84db0dc61b84004800b002900c6872851321b5009e00180270ec2099a013c7611fa6000c13a803102ba067cadc85a50ab6152c4c0867f0072043431a87bd004e3e5c9d7962507e900e60ae80030ec23f4c7dd82e309a20d34206846318f90006000810c806300c43b08fd2806300c431a80030e9609d40d8815d033e3eecadc85a50ab6152c4c0867f005200e479c80e5049e163c1a684d08063000c3a58275036205740cf95b90b4a156c2a589810cfe009c01c8029809604b44af8dae804f4cfc80240038006132c3b08255004e00a47e98e0f0ff602ba014cb0b0a3e46bc0ae819f01f20414850902900e211949fd40278ec2000c13f82ac8007014c001803128a201dc014922104d2015401382af0102039c15992530bbe06dc03e8fad04724394814942f25be30048e989190e4a44cc8508329015e0f3c093809b0529009ea2892212b7202b41e88b0b1c1e44cc05783cf00be229c454938f285203c42f581a30c0e0664a58949f0bbe439481491fb28fe009c37e86df04f64e041c580a881e302b4adc82512576300407e90a0815b514491080f52b724b2429192bb0a9602b405780f125be13442f8913281e356e42f581a30cfe186489983cf00be22a4a1494b10ff24394a6d92d6805301dc014805280ef000c3b0929880a7000c01895b900a64a6475194bd0b4a4a4403b822480a719440d18053066a0024003938114721b7c26c85d1065901de0c881bb019500c60018fb11fa61c5439d80290e621372014c0f50e2a56e475193890346001ca648199070a152c0b44003ab721d2c0018fb100523f2c2438fc300623f6ca6d8f3901e203d42a580ad28a202bc7c380770bd6068c1bf867f01ce18643848f4a81e31c7c25484dd0012001c3288a39074d02b607a854b06f901de26892df0be23d2a018c029101a3f2a014c0290c2600c4a7b803905dd00c601481990bbe3ddc38286131e961844057860703461d2cadc949f1e2651440188f8701ce017c453938f04f60e2c3fb8fdb28de0fb2014c3bf0bae10147ed400380060214014405382b221f2014c5210a4a00a495b80530ca230042ad909d01e2409a029c5250a4200a495b95b903460dfc8fc82c300a606342d6867f0a9602b426e8009000e28e2029c61d28a248740a99027034617acadc80f50a9619fc30b8619015e44b41e7805f115250a4a5880f121c642740258077078100a629095b905de09441e884850bd6066430886130bbe02bc89380291cde51440298705058648641e7805f114e22a49c7942904f652c40c2838b21be04945114485ab720bbc12883bf0bae4b0c202ce0f22ad0efe9c183bf285d0f460c8819703aa4e0c1dfc6df0a910bbe065819703221752128c15d033e152c251867f0c0e08c69c1942f00262c32001c74b04a2462c1778b0b22420efca288e0f021a484405785770f460f3c02f929d11524a7c8e99429211617ac1188002877f1d2c128918b0322300407c908a85df2c2c0dd427584ea4a647d88513251109d61e8851f0a0a3eea0ddd121231606ec7d840058976018c2278069000a096613a85050a263eca034c0691f7a14849534005806600142eb85d904b2144c2614005800a02147de400587ba02bc2ef81530066144c7198f151ef21ebc17784d500963cec07281b304263d3c24283bf080a00121dfc04b033e05742a5867f0c1604ec09883bf0db9135628993090987201c7ef44bb80c606c496792b1096e3f5c283850d25364afc0ae80330376071c89a90e90a2a1764025812902a6257a25bc1b1012912962528fbd0a1e3f5a252c5110a4a4ac2245c4870a463f5a229cabb09162e12182c437060a10d2024c04908a5128e0c6819f12fd0f4695785071fa501261e8851100910f467c7850f1f2906060c083d10a3e14948c341318cf6173c098448b82f205d45a7447d8916225a23ccdf7175a351411980c0886707cc07081c9086504f616c85f50279119610581c3048601c460084a30b720c4201ec03d0bed114e9258f930a2648ea227cfd1259e144c9564441921a4f1a1e8c44103010f2e1e883ca8187030c91b924b00b23e52216d123223e14148954389871209742164441a34a01648c4443b832646942f691928327064c292851323210ede0d1818d0fad0ae61db82b888671f7c1454431851620bc266442f84961d0a216c24b178510760d1840887af0f5c87043d187a249d4281926487a3138c28283d088271334201904085170a2c129824b17290f2e1e5926a8653) (ReplayFast.packedGroup 6 0x1c4c0cf80e700be07240e1824308661fb4600844b015a05740cb83dd104d002e07381970322002c01883bf0049002e0c8800b03fe0292005c02103221c4c07384330015039e0f5802e814b00840c581910e2617d407393a31802137a028cbb105ba17c47eb9223055247f2017c02f00a206241ef405180a204a40a58125014a014489f40a580be1d840cb93a3004219bc9ea832f0149049602881252746017c3b0859b02a22efc16381fa82971d8402893a300421c4c05f814b036e07920a5c1250296513c5df8382829707d402893a3017e04f41ab817c827b008421841298b4a049601080510e2617240cb8125143a4e8c3b080bf025104962e48197024a513c1af8396825300840a580e781ce04f2092c0f505da159405f8580805f00bc3cb802106f2017c3b0812500420de42cb85290251049607580bf004212e42cb8412814b06c40928597000100be010837904de01440c481c90486070c734844b08aa1d841ad8bbb0fda0f1c0178c551066317a02fc021017e10c2028c1910721008601080bf00a201b4ac68761014a01b405f958d01b2008402887ed0f2e087402f40a581b202943f68797043a1202052c40d0349017e93d87ff25b5008605f80510042065c036842b085205440f687610446029402f84ab095a0dd41c381d306120bfc0e582030b3a0782001c79d0005017e010805f02ba10ac0cb821703a64d743c7959f0e32115c11e87c7042a1692052c29d2b3e085a02fc02103da088c3b08151085210ac05f805100da08a402f80a5034a15fc14d95310a8e087435440a58ec20544214806d00be06942bf80870a8e1db202fc0210ec20544005c05f0015014603681f30ec2126c010819700da0e1cac6821703a611d406c935d2a525604acf84b3039e0f8c0a887c70f920754028859d03c2117c05284df042b067c2a6867e83c31fb40f04051806201440a3412981d6413c8d884030ea20472010c12902a211d401081870501081e226943083ff07243f64181854a166c07981d882531d8403681f3025210a42e485a501ea0dac0bd89910ce607fc103812b1db206049b5936318023bdc0e9855d042a167485180f3205508562bf87fd1761081e2e4816b0b4907fe03681290b92169421581f30ec2081c095816b8ab2074a094c06d03e61d8410081ff02524b7c0e6812b0b4a152c2ad94db0096091410a83b902d508563b0806d03fe4b7c09582010492062424e821484931d8403681ff25be04ac0e685a5040203d42ac84d129b607cc3b185270b3a49d440592cc848b03d42ef93b305250856025820b041a085412d422980da2642074c1d30ed60b92052c0a5066603a2112c42f00a508763f680530e8618140ebc9d90fc61f7c0d284bd19d506ee0c98f61234a14448c941b78bea0b641a685272551037e2068baa803706dc06f8bad0036092c60c401b803637c40db80df175a095c0eb8b3081bf06dc00d8df119c60ba406f824d183106de0db958d022a06ec11241b78bd606da0ddc22f01422eb400d8df10bd606c431e8177000a43e40d485431a8a11ac23c401b81b230640dd824d04962cc400d8bac837708746bf85b70142150c0dd421d843a089606c8c18843b17ac1e187ed0fc600cc12580a1175907de3b7839c838f0c5432a41bd81ea0c520ddcbad1be2034c6a241b788fa18320d5cc730b49063e08581d8830b068c0bd4159aa1e2aba0a9caaf030104d60cc83b6825b15ec10e8316824b458c8b5850522c9044e07f859a821312942274073976201cc29282dc808f0adc02341058a46122c24385f11e9103de30d80f7059503f610080411dc503e6408838d1f7e04aa07bc0f701fa08a2056c25903ed00c601880ac81e31fb439f87e90f960fca073c33d05b1017e0c883d100bd03962c583b0815f06940194031806214342909192808f0f247b74025804a011c18740ada31e04d48ce40299cba00a2054cc73155d020619c824480ff43d487d850b21ed01de0c98f6080e73d1c7a2851b1e9101a60348ad7049a095c5e1800d16b101a6034825304c20034561406984ba0984558405980d201cc77880591db901ce292851f1db501a67168e2b0a363892011c5310a6608f427a802280a71ee40298055905e2eb2029c7870f162dc2013c0050ca9002e03492bf1fae1434958400580aa028400581970332015408a8085004e025402983ff037a1d840398b0b000a1fb41f7883e80e71d84111859d1e91014e005819700aa045412b824d010a009c03b805280bf3a8c48c807280a71d840cb8199022a2d0c231809500be06cc02985db042d01de06c8055804e002c0cb8095033201fc042825704c22a645578b5900ee108c231876100a901fe0cb809500fe4ecc323407f8182032c0c688332766061c56b8afd086e0b445718087031d01de0c482230486128421a821907b1017e7a480559fae54647d14053832e02540cc8f370a3a3cea013c00b032e066401387130056045406c824d04ae2d3a013c7df004d01160158bb6804f065c00580c104c2095c1268027001a0284602402796aa03645ca400b832e066400580270066021404380c10fbe2b6a013c027032e02540cc8044808f00942908248808b147401cce0f028d002e01c81970332045404a80270ec201147b08b0b0446002c79e4039832e02549d984370c8e3d5a018cf610a16)) (q (ReplayFast.packedGroup 6 0x51c0138089022215dc001806f905e017e12b824d16a9000e7168223041a093c19f854d00063f5202cc0010046011c3b0802902be051c1bb818706da04340d582570b4d0146197806f06ed00a63b08005008e008c07a80510ab6152c2ac819f0052177c01393e700b2017c1bd80db086e0b9c045405f9ca2124422884770c1610dc1218aaf283501660b58051837a009a026d227074a48c2024c7df0d79011e04a80238046011c33c93b30bbd011e000802300161d84095803f02a2009477140238ec2002c0008023008e07342ad812a808f008c005802508d100c602383ca80470004009802502a2002c07e818107960ae499580cf0b0600c40118047808e0b0415a91c30a0a4702023c5e5054e486c90a8503241d004e0058021008e02fc00984cd010e01da009c0210016073409585590092004c1bc83390aee021c7888f2701e63d82024c00b025600840968048808f004c005812b039a1564010802300920c6418b4023804202041bc401380160734095855900422ec402385110a1e3dd47c2804906f611fc728401182760432000c76100260044000802328a2309459683092ad2415c1ba402383a60042000c0110002004c01180070db6085a011c0f52706068c18a817b0c0e074c5f18214800300440098c250ec2000400380230656088c585836a80470084a28820d05d613c41798403011215dc1b68f94800300440108013184a1d84000945100461fcc975804d041a4ddc27882f30f2e08941508402809b51441e0807126924a7c36f84c5051203ac053849d0601008e0098283050e0ebc36f86e1078251443b08013184a13c4008820d045600843f98075053e08942ce849505e500463b0801300225144612832f165900460098c250ec200040269383285e009c00386df00460a2414380e306120c1c008404d80da068c0098c250ec2000421a8437009a2c2c30c81a1041e054c21e819a809b004c21b839f086a30943b0800128a203d402880590046013424f81f10c4a0fec420807280a310d4612828f28a2383c182804d094201441bc80a90fe50146075805109e20bcc23180890eda040c7ca405187420dca009c7610002514400980510016383c585807d00be0c2c21a8305009a128407582cb05e6118c0448f751f0a0de45fa407d80a200043b080130c0e068c07a805f00fa060a03ac49b00e901f6a288e4701ea08540e94075a8a2196c1a58347267a1172039d45100e601d430b865307fa08141e0407585f203ec16d4073834601d430c817305d5017e036809480a300043b0841d00250136036849f0609008e1bc84b90185004ea2893a312324b7c011802700261c4a013c00b004d008e0108027004204549d1945100c62ec2009c073176201442f8851b0a4a3eca000d49327ea514407a80010ab2004c72382511762008c48c92df09a2014429282f50556172c7bc4023a8a24fd472382510839004e2ef8723009a19e437b82868003000400980230e46177c0bf800504ed008e9fa801328a203d403e802325be2c2c02f407d9232383c02fc1a302d1008e30d80f500462ec419380988047002c00281c68027514407a85510026002c0514013a7ea514475d831f10ee06d460080f6800300042ac88770e36004c0268679050e1bdc2ef4013a8a24fd45fa861b021e0ac2000d3f528a2004c01181d1010e1db403e8bf500023e1402f8f7480fb51449fa8b2d01ea01342ef86db00fa001411c80df12324b7c04cc10509a1008e01193f528a22cb407a8099013a177c02682870db601f4423800502820d8c11c867318024b7c26884f1048e100c135853d03f20bca04ec0230132152c9fa945101ea391c18c809d01c60d2c0d18ba50cfe532430c83df065502761ac8bf4804751449fa86df0e464e041e08e4717ea04fc03a834b0046094425c8aa70042088c1cc402380462fd2009c0130dc20a7a011c1030c35004e06e80070026474c0d193f52992008c5d28199013a026471e40a3a7ea001432a85df1c8e0c4202fc05f01be121c164876c80bf017c05140df9a22017c925400197ea1e1400040db81be0b1406d82bf05823e5206fc0df1eda036c16491e081bf037c7d182bd1f15037e15d8b1281ab018c0a740ad8042032c05080ad04ae2ea2056c021019631e469f84170142020c5d48137088a0364a948c110042032c1ff8ba918f234fc67e8083026e11ac06a849303b605dc6f3828f01de378a055c24d0065029632a85c880bf02ac7c98521248500c63b0800b004200c4208871300be0294293924a814b002c3b08411274601742ad81f300421c4c01280a5219648ec808834d22d2084c06f40a5882200841c9405f804200c420887130016149c921403182a21d8400585a52486491440c9228804b078c017400b8ec20e1c00580e7004a060c0c48b0b014a00c2012c7610016039c0cb819101c2049401280ad00bd04960cf838707ba30e42a58131072d02b60c8800b03921fb4585876101ce00943b0802103221c4c0738433015903863b0800b03ce4bfc1c3802101ce065c0c884f9004a017c0e48b0b01c21fb405640259616051a005c76101ce065c0c8800b02ba009409283d102521694a1782310dd61b7c10a808a8253386c749851f1d150496012800b01ce051c0cb83dd033e05742d28c3907060e742a5867b0e1d009601081910016) (q (ReplayFast.packedGroup 6 0x224442581a30e261a8c1a6833d099215f441586670a4e17ea00ac1a3001207cc0c4813c8013002400a80d70049002602e803f0012004c821403f8012068c389818901d64f6c1958449007e01c41a1936306720d141a0880300d20fdca2d80b90c8e0c5c0264071807e068c0c4844900120fe4034c03f0346062422480090e2601a408683f1034a4f4488e4069905e022a02ec08b031220bca04403f834600243f68189089203ac01f940709f61ce424f85ff011e0d249df86c10cde0cac9ed871300e224ec144837b1772003c034816312f201740ad403f8012068c3f6818901d619bc195808b0cee0a6414b833910d652dc43780db007e20cc635408f831203ac0d187ed093e0d14078408b80260054060824d011603040d1863d0e25022e0d18713002a03040bb808b010600bc0ef80d710f21bb46cf408b807e323200ac1890051002604580150346062432a80091d464e8c1df81528013023c0d1801503121d84004408f83460054052408b9b4210da044c1a30312021e22081ac8103010411180730bfa3cf4041857e80ff018c8bd407d9b3220bc11d4077801605ea03ac46d010a4fe2039c7ed00e600cc020802100ea05e40bb825701422d1203ac02b04ae114a039c02103521fb40208063004e44c2030c3650b75007619d833926c600741ae8061209d01c61ff83ab0c8d019e19e80c680cb06640d8808500c6103409a87611f9101663f680ae809f307c3ef8c268097152c0ae819f0016260411f867e808f1c4c020c021022900de30b9368806338146d886f5177900be3e08e22804b39dc41d82fa804733441b38db08027004c0d18023004a00bc010810d0846103c62e40258046004c0d1882f004a00be018805d04f9009601080bb0846103c62f40238026008c4178025004202ecad0842317960094011882f004202ec1ff84992ac6108c5b08013004a008c41780210176108cad0802101760ffc24c956300be11d42588353010a151c63f8ec12676218421c88671b020a3c6414025804620bc009803100da0302011c02300260094018806d1629009600980212b4204342118bc9004204341ff84992ac6108c5af8021021a106c04692ed06a60e0423780132b420ffc24c95630db2108c0118025102a14fc0e993b30ede320409c868b005e31141518c3505e202c40b083eb0442220416992f1099e53540e08e2c805f0c842238375111e061c4338e8d047500966d880210176108c6464023883e20ec4198c8c8027008c009840b107622f2009c013004a01740118387005e358c0868da9080e02fc132808d099a00a49d983231b4500be009802500ba008c1c3882f0e2235940608407017e09946958029027a4ecc1918da4804b008c0098421081e00bc4178d628047004c40587ff07fe008c0208421005e18c46d486af276613046d187d3004a00a41268716804b36a41898025006e2e4a020c0230026205c3ff83ff00ba043405f81c90e2600a409e80411066125c023804b011a1064635404b870229841ce847b019a109c6d18149128a05bc64981fc808f33c460a8d9c8083008c0098db1083e3232011c013105e20ec01780c1017e07245ca80290516010420c8d2b09820e743e9876f004612341aa82fa8083004c01fc83b105e31b2009c80b0ffe0ffc01081150846103c20d803f0932558c26980d9105e008408a8c8716c220bc6298bcb27661ac40bb8013190500fe0108115007e363c0468d870b261abc06c93b307e2004c6c1403f905e317a01bc16f002500c60d88219005e20bc20d87ff102a02341c3839d08f600dc3f3816d0ed62f74014824d006100de23d8037009e02ac0144037870e068c0bd8059006500c61c381a302f600cc30487e704f2525c749867e805f10842118c6c804b12843f58e4e802715543b940098012169400c855b0ab200940f987130bbe00bc020804b0a8a004c10081af07ce04241c4843a805f00649848396804b00243898019005e0f7408a80250082012c48681b8805f002438980190502135c2ac8115004b056429e9191234a469c1a681930f5e305c047817700ce43e2004c01900161954004800b0caa1c4c00c85d7004a0174014833d15324ecc1a7854708c22eac119808c804b002c32a871300ba00a40bb8a99010a2abc03f83951eb90066013812b003201c438940198b36009400c81150062072407f810b007e0a9404f81d8803300940958031022a00bc01b8615003200fe09580ff25ea0a9201bc031004a055408a4025804a04ac01881b10a7a0f840d9842d00ce24f40c74025825600c401294cf00ca044c1524031804e04ac19283cb0062009404a403180e61c4c013804707fe20541eb807725524a5427584e9006e179403a8899260a009c039812b008e0de41908031108a0ce40c04031a55200c470b921a806f4a5401b812b184600fc90d837906f62eec048826906420c1c152806703b2026c8958127078a0a5203bc073072501d61c786ef05be0dea039c027025601c6010809480bb002c2d840598016045412b826100a315845c94047804e0172014c271063600b2001c2170e2500063b0800301ea06140238003000204ac0e68559004603d408a84d1011214f47db8fc9069a15dc9d34003808e00043b0802900a201640508003030e0dd2001c023022a01640008023008e1d84014805102be) (ReplayFast.packedGroup 6 0x54a46fe8d030d6e116c63e4015802a1dbc0c3882f004a3774a9482271a0901360108024804f0da423680b1082a009a001c0031301012600187d6808b000c33f40438006060a01fc00302f50076104801c806f000c01b403d8272401c0ee843910f6402c74a401d8e16003a00cc01d003100de60092df048100d600184088057000c07a8076804f092c01f401f905e2cba00ec19901f1006e1258354802f008403e4015870e4fda004c00b04c9001e247826c8007000c004804103120054003805e802b0024001802103120c0c003c0a10011000e00e801b034619ac00384d100061c64004802b002a01040108033002e001421f87db02ce4cfc41590c0802f068c0038009003600ac02080210312005c9ed832b089224ec0b181b8802f00240d1800708ea005c24c84b50b92009c1b8802b0cd6134474b801d003e576c82f83bd0301007e01380330012068c23a8017093212cc25a8021031219dc42e845906620b8404a890d003d009e0d18007031203ac3cb89d90e59007600d8009002e12640d1866b000e1344001871908ea44fc3e287db096600142e483e70039006e00b85430011005e0d18007002a005c4178df4802f068c335800709a21dbc01580150012062403981a509ee13cc1aa849700c200fc0c385f2800f00540d180090312006c0138017000e00760048021012a00242a1819f002a068c02080210cee19d433581b9037e20ac019866f2682028427280370375001e0048499004e007400b819f03460104010913f03ca097c035903307fa06e400380a111d9009e00e8015001200840d18189004d007e00a800906a2028400f402780f606a200fc0c510563a7a00ec017033e068c00480410042028400e801f282a059c2a187ed010200f40f2401f801202840cf81a3008200840c4890d2762021a00ec19f0346002402080210312007448681a90112150ca09401d8012081c0cf81a300820084335867300f201fc0e287d510d617dc0f2899d0fd9005e00a81a3001201040c4801702ee009c021801d006620bc027401d82de002400a81a30082062489f8035003a03ac1e98403209d007600a8009034644fc01a8543093254a400f820707e6007404b401f8312068c33783e526822f2432f82850202007c4f74043802a06244178c16806b16449744027801200840d181890bfa01ca00bc0150012068c0c4801700371f7c0394017801200840d181890cee126400b801b0892009c78b8bd7179e02840d384710ac651b417e8307023a00d41ed8ec6804f002401081a30312110200fc009004206241da401b8346009c00481190081005e0048085008100560d180090082062400a8dfd002e309c02c8543011a01a40508bbc802f068c70540158346002400a801b1bed00560048041002e007c00a80430eae05dc448884b0125010e0d180910089005600f8009002a11bc2398043011d005600a80090312068c00b8073093201342128043003e0024050808e80870db431f4015831200240d1801700e6007c010867706a602841ba808f08de00541dd853f07021094337890d01da11049598eb928320014097401f802e068c0048041031219dc610807300b6007c5e980a116aa2f2c05b846d0106108c60882d5000207bc37580e91045007e004801f093600840c4867706e20e8c16b888d17da003c021805c803f062407587970e861af482740178b220024020804901ae007c04580910eae224c43280170012010404280528123068c33584d1030e1dbc1aa8de680a7022c00f80530092068c08d8091030e379a048c00908e2035c0d1857f0012010424c804d07fe213a045c0090092035c2c881a30116010200fc04901ae16440d180090082007c045c0450eae224c432801701422d8200fc0490fba068c0048041003e0da466587e100d20054650401f8422014c02487dd0b22068c0048041012200540458069003e332a048c59103460024048804080a701243ee85910346002402083530142014c047801509ee02463f080b1033a08d40bb8d88811f035c0d180090082023c0228b61170218f40418417005d023e2c8808b03460024020806919960b34643408b834600240208ca11aa202c40bb823480a7002405083530092035c3ee81a303120dc40758797209e014c3c581d70116005466f408b8716035c004821f030e02b2034c75702ee05c444840498fba16440d1800900820624610863d0fc62fe400a8bed00b601241a980a116aa04dc23580d303de01a45e9837101d61e5c3a186bd000a427a034c591001201040c480b10246020c5e5405b88ea0022024c1890346002402087dd18421f8c5fc801517da106c24c863d00ba04cc02680691796016c041948506da1d445e9887f10ca22c409082cf01a20124146937680d3062489b84c7179501760d1800900820624610863d04562d5409b80d303de2f2c002836d219501362588008802b002424c80210346062433b814509da0e042378425121a4c440a184ae8013062401480250312068c00481f3002a0a2c35180d7009a164402e8b9500d201c66588369016211b432e4069834600240f9801500ba2e540c4828b0cd6061c6cc83550ede4fda02ec83b009b06240d1800903e600541458db1177a1224233889d0476061c0118cd10162032201fc3690e4d0056012801501ae125c7338893109a)))) (q (q (ReplayFast.packedGroup 5 0x5400783b5000e000404281e9047603d4125803f1c361d847b087fb0066012c01c400f80260082003c0130022000412580150d6a001c00793a8800f20bc0038017003601240038001049600540e9801d1985006e00b801b070e20bc00980110002092c00a80d7004a074c10b876f0eea1f340138ca900c602140178ccb00ca3324345803d052205bc65081f104e5009641780130002092c008883b0362084400a80d7045e00fc3168085005e1c4c032802127b60cac1da816507363cba010c011010a0004125801501ae410c1928f16803720bc000824b002a035c11780eb00360084551826280430004125801503a6325c00ec76f004d006e00a859100221ad400d4017905e004400380150b221ad40c3801719fa006e1b08056802f061ca9480488023004441d8001002a00442448467113a08ec015810c80230044086804100da011c3b08015069a149c036800b0002092c00b8c012321005e00a800b01ae426c2318c6a802300542c880410002092c06b86b5105e045c0038017030e01c2003c00104960054059801b0f3a1edc2ab4001800e028400e8b5f003a000411d801501ca08bc00380210db2043406b86b50106116c5b78bbd0a8254a43194001845e001c010801d0db2004c00a8bbd242e22440ca821716be043404180010fa21f4c5d9801122b500764178007004203041268085081a0132003c007107620bc5ca80bf04120534417883b002a164406b86b5045e543ca918719004a045c126803b091a12fc679801d093e1e0c65880230de21da43b580b5008a3f7408f85ad07990096012803b829a31cc0214025817e20bc41d8013002a032c1268d651866003e0ba8024800f004c00a822f000e2e4c05f810d2812003c2c983a918660096448819501a9003e05f810d002a035c35a8db1092e003c19e83170179003e6d8822f017e502400a8187003a039411d81570075001e009801501ae1ad41298489115620cc97888e9145a001c2c98bbd017e04346688187003a039436280bc800f20cc5de82530026122400a88ab25e223a45168833017e0434668950f2a461e043b7823b000e38143ec808d001e1b142004007802a22ac447890b04a61ad4344800707d2397a00ac015009e0284012404f80aa2eaa024c48d0475007e0c6819900923d7a00ac04f004a008400a824b04224ecc009801f051e018c042805908da11e4417823702ee37d2027c025002a013c00f805301620166662882f198d007e010801f0181014e009824b0272086c3228885032a041a027cdef105e37c2011c02306de0f52026c761012a3d8200ac015094e009200ac187009a032c1d680151b3a) (ReplayFast.packedGroup 3 0x20cc0c3823b0dce22140ca8e050842095c09c8006801f000c12b8013001e368c657864500e9003e00980030422119c4198e050062008c668822d110e02c429d8443117202340fb82f6800f018c08340038006095c003828f010a018c2108713006e20cc6fe834d1eb64644a2e9176800f000c000802c8007000c042806304ae06c400f8d9d0b4a003a001c0010362095c0318085003e300c10580071b3a003c00180370ec20062007c713069a0cf403393a3231d001e0d8825700c6021400f8713010a018c6ce834d0aa61c4c6ce834d1f6e2464a568db08003001c0088001002a02140f4823b01ea010c00881b1045e)) (q (ReplayFast.packedGroup 2 0x284000800308de12dc042800d0766120c83987611686167c12b8f60801b085c001400780de1b62001c00100060034014400380060144419883b1779000e0018257081a021425b87611ec1000e0018257001e001c6d1801110f6219ca2481870475004600382570006368c09c8645290a31aa003c00f0006) (q (ReplayFast.packedGroup 1 0x452000c00100520104001c00301b2000c002822b0362001c3b08001096e02142cf8f60800b06c4006800f02ce0634002803e801f0284001400d8006) (ReplayFast.packedGroup 0 0x400183870011000e00280030195001600180350016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32460 : (runProg 6 (evenMask 217) (s32460,get4 s32460 0) p32460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h72 h80 h84 h100 h103 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32460 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3060 60),(R Z6944 u80 80),(R u1 Z5 1)⟩,⟨(R Z617 u80 80),Z4318,Z7567,(R Z617 u80 80)⟩,⟨Z1414,Z5263,Z1414,Z1414⟩,⟨Z2213,(R Z5843 u120 120),Z2213,Z2213⟩⟩,⟨⟨Z157,Z3451,Z7121,Z157⟩,⟨Z927,(R (R Z4636 u103 103) u120 120),Z7728,Z927⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5399 u84 84) u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2329,(R Z6301 u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u8 Z362 8),Z3651,(R Z7305 u80 80),(R u8 Z362 8)⟩,⟨Z1128,Z4986,Z1128,Z1128⟩,⟨Z1819,(R Z5561 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2524 49),(R Z6716 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z534,Z4074,(R Z7442 u80 80),Z534⟩,⟨(R u93 Z1281 93),(R Z5126 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2002,Z5688,Z2002,Z2002⟩,⟨(R u126 Z2780 126),Z6810,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7011,(R u65 Z32 65)⟩,⟨Z696,(R Z4406 u120 120),Z7618,Z696⟩,⟨(R u60 Z1432 60),(R Z5302 u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2236,Z5982,Z2236,Z2236⟩⟩,⟨⟨(R u65 Z226 65),Z3495,Z7158,(R u65 Z226 65)⟩,⟨(R Z986 u84 84),(R Z4705 u127 127),Z7769,(R Z986 u84 84)⟩,⟨(R u93 Z1591 93),(R Z5442 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6354,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u8 Z378 8),Z3712,Z7357,(R u8 Z378 8)⟩,⟨Z1148,(R (R Z5020 u100 100) u127 127),Z1148,Z1148⟩,⟨Z1835,Z5599,Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6739,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z557,(R Z4127 u84 84),(R Z7464 u80 80),Z557⟩,⟨Z1336,(R (R Z5156 u100 100) u127 127),Z1336,Z1336⟩,⟨(R u8 Z2050 8),Z5733,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2844,Z6832,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R Z7070 u80 80),(R u65 Z65 65)⟩,⟨(R Z772 u80 80),(R Z4510 u127 127),Z7658,(R Z772 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5334 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2255,Z6062,Z2255,Z2255⟩⟩,⟨⟨Z292,Z3540,(R Z7198 u80 80),Z292⟩,⟨Z1004,(R Z4920 u127 127),Z7808,Z1004⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5477 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2449 64),Z6442,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z481,Z3759,(R Z7402 u80 80),Z481⟩,⟨Z1186,(R (R Z5053 u120 120) u127 127),Z1186,Z1186⟩,⟨Z1945,(R Z5627 u103 103),Z1945,Z1945⟩,⟨(R u113 Z2613 113),Z6766,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z573,(R Z4186 u127 127),Z7491,Z573⟩,⟨Z1359,(R Z5194 u84 84),Z1359,Z1359⟩,⟨Z2156,(R (R Z5762 u100 100) u103 103),Z2156,Z2156⟩,⟨Z2863,Z6857,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3393,Z7089,(R u1 Z103 1)⟩,⟨(R u8 Z794 8),(R (R Z4558 u100 100) u103 103),Z7689,(R u8 Z794 8)⟩,⟨Z1500,(R (R Z5363 u84 84) u100 100),Z1500,Z1500⟩,⟨(R u45 Z2302 45),Z6154,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z340,Z3593,Z7272,Z340⟩,⟨Z1096,(R (R Z4951 u84 84) u127 127),Z1096,Z1096⟩,⟨Z1763,(R Z5522 u100 100),Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z6570,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z505,Z3866,(R Z7423 u80 80),Z505⟩,⟨(R u8 Z1211 8),(R (R Z5087 u84 84) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1968,Z5658,Z1968,Z1968⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R Z6787 u80 80),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z591,(R Z4238 u120 120),Z7516,Z591⟩,⟨Z1393,(R Z5234 u127 127),Z1393,Z1393⟩,⟨Z2182,(R Z5798 u120 120),Z2182,Z2182⟩,⟨(R u60 Z3006 60),(R Z6886 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u60 Z3064 60) 64),Z6965,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4338 u103 103),Z7576,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1419,(R Z5270 u100 100),Z1419,Z1419⟩,⟨Z2218,(R Z5856 u127 127),Z2218,Z2218⟩⟩,⟨⟨Z161,Z3456,Z7131,Z161⟩,⟨(R Z933 u84 84),Z4651,Z7736,(R Z933 u84 84)⟩,⟨(R u29 Z1556 29),(R (R Z5408 u84 84) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),(R Z6309 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z366 8),Z3671,Z7314,(R u8 Z366 8)⟩,⟨Z1134,(R Z4992 u100 100),Z1134,Z1134⟩,⟨Z1823,(R Z5568 u120 120),Z1823,Z1823⟩,⟨(R u49 Z2529 49),Z6720,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z539,Z4086,(R Z7447 u80 80),Z539⟩,⟨Z1304,(R Z5137 u127 127),Z1304,Z1304⟩,⟨Z2033,(R Z5697 u127 127),Z2033,Z2033⟩,⟨Z2796,Z6816,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R Z3209 u125 125) 126),Z7022,(R u1 Z37 1)⟩,⟨(R Z720 u80 80),(R Z4431 u100 100),Z7635,(R Z720 u80 80)⟩,⟨Z1445,(R Z5313 u84 84),Z1445,Z1445⟩,⟨Z2240,Z5998,Z2240,Z2240⟩⟩,⟨⟨Z244,Z3503,(R Z7173 u80 80),Z244⟩,⟨Z992,(R (R Z4718 u120 120) u127 127),Z7776,Z992⟩,⟨Z1627,(R Z5453 u127 127),Z1627,Z1627⟩,⟨(R u45 Z2385 45),Z6366,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3719,Z7375,(R u65 Z434 65)⟩,⟨Z1167,(R Z5028 u127 127),Z1167,Z1167⟩,⟨Z1839,(R Z5604 u120 120),Z1839,Z1839⟩,⟨(R u49 Z2578 49),Z6743,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z561,Z4143,(R Z7470 u80 80),Z561⟩,⟨Z1344,(R Z5164 u127 127),Z1344,Z1344⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R Z5739 u120 120),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120)⟩,⟨(R u64 Z2848 64),Z6839,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,(R Z7075 u80 80),(R u65 Z69 65)⟩,⟨Z778,(R Z4516 u100 100),Z7663,Z778⟩,⟨(R u29 Z1483 29),(R Z5340 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2262 60),Z6102,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R Z296 u72 72),Z3564,Z7227,(R Z296 u72 72)⟩,⟨Z1008,(R Z4927 u100 100),Z7818,Z1008⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5493 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2457,Z6462,Z2457,Z2457⟩⟩,⟨⟨Z488,Z3793,(R Z7406 u80 80),Z488⟩,⟨Z1196,Z5064,Z1196,Z1196⟩,⟨Z1950,Z5633,Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z6773,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z577,Z4198,Z7495,Z577⟩,⟨Z1370,(R (R Z5204 u84 84) u120 120),Z1370,Z1370⟩,⟨Z2160,(R Z5769 u100 100),Z2160,Z2160⟩,⟨(R u113 Z2928 113),Z6863,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,Z7095,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4567 u100 100),Z7698,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5368 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),Z6202,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3614,Z7281,(R (R Z349 u72 72) u103 103)⟩,⟨Z1108,Z4961,Z1108,Z1108⟩,⟨Z1773,(R Z5528 u120 120),Z1773,Z1773⟩,⟨(R u113 Z2511 113),Z6594,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z509,Z3881,(R Z7427 u80 80),Z509⟩,⟨(R u8 Z1217 8),(R Z5101 u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1974,(R (R Z5664 u100 100) u103 103),Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z6793,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z599,(R Z4251 u127 127),Z7533,Z599⟩,⟨Z1400,Z5242,Z1400,Z1400⟩,⟨Z2187,(R Z5807 u120 120),Z2187,Z2187⟩,⟨(R (R Z3046 u124 124) u127 127),Z6896,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3068 60),Z6975,(R u65 Z24 65)⟩,⟨Z671,(R Z4366 u127 127),Z7592,Z671⟩,⟨Z1424,(R Z5284 u127 127),Z1424,Z1424⟩,⟨Z2223,Z5907,Z2223,Z2223⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3463,Z7139,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z959,(R Z4671 u127 127),Z7743,Z959⟩,⟨(R u29 Z1566 29),Z5425,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),(R Z6322 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z370 8),Z3679,Z7330,(R u8 Z370 8)⟩,⟨Z1138,(R Z5001 u127 127),Z1138,Z1138⟩,⟨Z1827,(R Z5577 u120 120),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6725,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z546,(R Z4106 u120 120),(R Z7454 u80 80),Z546⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨(R u8 Z2040 8),(R (R Z5709 u100 100) u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6821,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 (R u60 Z3270 60) 64),(R Z7053 u80 80),(R u1 Z41 1)⟩,⟨Z729,(R Z4466 u127 127),Z7641,Z729⟩,⟨(R Z1462 u124 124),(R Z5321 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2245 60),Z6018,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u8 Z261 8),Z3512,(R Z7188 u80 80),(R u8 Z261 8)⟩,⟨Z996,(R Z4905 u84 84),Z7785,Z996⟩,⟨(R Z1654 u128 128),(R Z5463 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2395 45),Z6402,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3733,Z7381,(R u65 Z447 65)⟩,⟨Z1175,(R (R Z5035 u103 103) u127 127),Z1175,Z1175⟩,⟨(R u109 Z1905 109),(R Z5611 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),Z6752,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z565,Z4155,(R Z7475 u80 80),Z565⟩,⟨Z1348,Z5173,Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R (R Z5749 u120 120) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,Z6843,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3339,(R Z7080 u80 80),(R u1 Z89 1)⟩,⟨Z784,Z4531,Z7671,Z784⟩,⟨(R u93 Z1487 93),(R (R Z5348 u84 84) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2290 u100 100),Z6118,(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩,⟨⟨Z300,Z3572,Z7250,Z300⟩,⟨Z1015,(R Z4936 u127 127),Z7823,Z1015⟩,⟨Z1736,(R (R Z5505 u120 120) u127 127),Z1736,Z1736⟩,⟨(R Z2483 u80 80),Z6485,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z497,Z3813,(R Z7412 u80 80),Z497⟩,⟨Z1200,Z5068,Z1200,Z1200⟩,⟨Z1956,(R Z5642 u127 127),Z1956,Z1956⟩,⟨(R u60 Z2646 60),(R Z6779 u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z581,Z4207,Z7503,Z581⟩,⟨Z1381,(R Z5218 u120 120),Z1381,Z1381⟩,⟨Z2170,(R (R Z5775 u100 100) u120 120),Z2170,Z2170⟩,⟨(R u126 Z2978 126),Z6867,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3418,Z7108,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4587 u100 100) u127 127),Z7706,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5376 u84 84) u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2317 109),Z6258,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u8 Z354 8),Z3633,(R Z7295 u80 80),(R u8 Z354 8)⟩,⟨Z1116,Z4970,Z1116,Z1116⟩,⟨Z1789,(R Z5538 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z6630,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z513,Z4050,(R Z7431 u80 80),Z513⟩,⟨Z1229,(R Z5114 u127 127),Z1229,Z1229⟩,⟨Z1984,(R (R Z5671 u100 100) u127 127),Z1984,Z1984⟩,⟨Z2750,Z6798,Z2750,Z2750⟩⟩,⟨⟨Z606,(R Z4270 u84 84),Z7542,Z606⟩,⟨Z1406,(R Z5248 u100 100),Z1406,Z1406⟩,⟨Z2199,(R (R Z5822 u103 103) u127 127),Z2199,Z2199⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6933 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 Z3072 60),Z6995,(R u65 Z28 65)⟩,⟨Z692,Z4379,Z7607,Z692⟩,⟨(R u60 Z1428 60),(R (R Z5291 u103 103) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2230,Z5966,Z2230,Z2230⟩⟩,⟨⟨Z194,Z3488,Z7150,Z194⟩,⟨Z980,(R Z4692 u127 127),Z7754,Z980⟩,⟨(R u93 Z1580 93),Z5432,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6341 u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u8 Z374 8),Z3688,Z7344,(R u8 Z374 8)⟩,⟨Z1144,(R Z5014 u100 100),Z1144,Z1144⟩,⟨Z1831,Z5593,Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z6734,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z551,Z4122,(R Z7459 u80 80),Z551⟩,⟨Z1329,(R (R Z5149 u100 100) u103 103),Z1329,Z1329⟩,⟨(R u8 Z2045 8),(R Z5724 u127 127),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6825,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u60 Z3281 60) 64),Z7060,(R u1 Z45 1)⟩,⟨Z748,Z4492,Z7650,Z748⟩,⟨(R u29 Z1468 29),(R Z5328 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2250 60),(R Z6042 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z281,Z3531,(R Z7192 u80 80),Z281⟩,⟨Z1000,(R Z4911 u100 100),Z7801,Z1000⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5468 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 Z2409 109),Z6418,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z472,Z3739,(R Z7398 u80 80),Z472⟩,⟨Z1180,(R Z5041 u127 127),Z1180,Z1180⟩,⟨Z1931,Z5618,Z1931,Z1931⟩,⟨(R u113 Z2603 113),Z6759,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z569,Z4167,(R Z7484 u80 80),Z569⟩,⟨Z1355,(R Z5183 u120 120),Z1355,Z1355⟩,⟨Z2145,(R Z5756 u100 100),Z2145,Z2145⟩,⟨Z2856,Z6850,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3357,Z7085,(R u1 Z99 1)⟩,⟨Z789,(R Z4550 u127 127),Z7680,Z789⟩,⟨(R u93 Z1493 93),(R Z5357 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z6134,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3578,Z7259,(R u8 Z310 8)⟩,⟨(R u93 Z1082 93),(R (R Z4942 u84 84) u100 100),Z7835,(R u93 Z1082 93)⟩,⟨(R Z1759 u100 100),Z5514,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6538,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z501,Z3832,(R Z7417 u80 80),Z501⟩,⟨(R u8 Z1204 8),(R Z5077 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1962,(R Z5653 u100 100),Z1962,Z1962⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z6783 u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z585,(R Z4216 u100 100),Z7508,Z585⟩,⟨Z1388,(R Z5227 u103 103),Z1388,Z1388⟩,⟨Z2177,(R (R (R Z5785 u100 100) u120 120) u127 127),Z2177,Z2177⟩,⟨(R u126 Z2991 126),Z6874,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨Z141,Z3432,Z7114,Z141⟩,⟨Z906,(R Z4625 u103 103),Z7718,Z906⟩,⟨(R u93 Z1532 93),(R (R Z5389 u84 84) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z6278,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u8 Z358 8),Z3642,(R Z7300 u80 80),(R u8 Z358 8)⟩,⟨Z1121,(R Z4978 u127 127),Z1121,Z1121⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5547 u100 100) u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2519 113),Z6683,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z522,Z4056,(R Z7436 u80 80),Z522⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5120,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1996,(R Z5681 u103 103),Z1996,Z1996⟩,⟨Z2770,Z6804,Z2770,Z2770⟩⟩,⟨⟨(R Z613 u80 80),(R Z4285 u84 84),Z7547,(R Z613 u80 80)⟩,⟨Z1410,(R Z5257 u127 127),Z1410,Z1410⟩,⟨Z2209,(R (R Z5828 u103 103) u120 120),Z2209,Z2209⟩,⟨(R u60 Z3055 60),(R Z6939 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u60 Z3061 60),Z6947,(R u1 Z9 1)⟩,⟨Z618,Z4322,Z7571,Z618⟩,⟨Z1415,(R Z5264 u120 120),Z1415,Z1415⟩,⟨Z2214,(R Z5846 u127 127),Z2214,Z2214⟩⟩,⟨⟨(R u8 Z158 8),Z3452,Z7128,(R u8 Z158 8)⟩,⟨(R Z930 u84 84),(R (R Z4646 u103 103) u127 127),Z7733,(R Z930 u84 84)⟩,⟨Z1553,(R (R Z5402 u84 84) u127 127),Z1553,Z1553⟩,⟨(R u45 Z2330 45),(R Z6302 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z363 8),Z3652,Z7307,(R u8 Z363 8)⟩,⟨Z1131,(R Z4987 u120 120),Z1131,Z1131⟩,⟨Z1820,(R (R Z5562 u103 103) u120 120),Z1820,Z1820⟩,⟨(R u49 Z2525 49),Z6717,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z535,Z4079,(R Z7444 u80 80),Z535⟩,⟨(R u93 Z1286 93),(R Z5128 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,(R Z5689 u120 120),Z2030,Z2030⟩,⟨(R Z2783 u120 120),Z6811,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7014,(R u65 Z34 65)⟩,⟨Z714,(R Z4408 u120 120),Z7621,Z714⟩,⟨(R u60 Z1433 60),(R Z5303 u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2237,Z5986,Z2237,Z2237⟩⟩,⟨⟨(R u65 Z227 65),Z3496,Z7161,(R u65 Z227 65)⟩,⟨Z988,(R Z4706 u127 127),Z7770,Z988⟩,⟨(R u93 Z1593 93),(R Z5444 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2382,Z6355,Z2382,Z2382⟩⟩,⟨⟨(R u8 Z379 8),Z3715,Z7363,(R u8 Z379 8)⟩,⟨Z1154,(R Z5021 u103 103),Z1154,Z1154⟩,⟨Z1836,(R Z5600 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z6740,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z558,Z4134,(R Z7466 u80 80),Z558⟩,⟨Z1337,Z5158,Z1337,Z1337⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5734 u120 120),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2845 64),Z6833,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,(R Z7071 u80 80),(R u65 Z66 65)⟩,⟨(R Z773 u80 80),(R Z4511 u127 127),Z7660,(R Z773 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5335 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2256 60),Z6066,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z293,Z3542,(R Z7200 u80 80),Z293⟩,⟨Z1005,(R Z4921 u84 84),Z7809,Z1005⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5480 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2453,Z6450,Z2453,Z2453⟩⟩,⟨⟨Z483,Z3761,(R Z7403 u80 80),Z483⟩,⟨Z1191,(R Z5057 u84 84),Z1191,Z1191⟩,⟨Z1946,(R (R Z5628 u103 103) u120 120),Z1946,Z1946⟩,⟨(R u113 Z2614 113),Z6768,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z574,(R Z4187 u127 127),Z7492,Z574⟩,⟨Z1360,(R Z5197 u84 84),Z1360,Z1360⟩,⟨Z2157,(R (R Z5763 u100 100) u103 103),Z2157,Z2157⟩,⟨Z2893,Z6858,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3394,Z7091,(R u1 Z104 1)⟩,⟨(R u8 Z795 8),(R (R Z4559 u100 100) u103 103),Z7690,(R u8 Z795 8)⟩,⟨(R u29 Z1501 29),(R Z5364 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z6155,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z343,Z3594,Z7273,Z343⟩,⟨Z1102,Z4955,Z1102,Z1102⟩,⟨Z1765,(R Z5524 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6574,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z506,Z3868,(R Z7424 u80 80),Z506⟩,⟨(R u8 Z1213 8),(R Z5092 u100 100),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1969,(R Z5659 u120 120),Z1969,Z1969⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R Z6788 u80 80),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z593,(R Z4239 u120 120),Z7523,Z593⟩,⟨Z1394,Z5235,Z1394,Z1394⟩,⟨Z2183,(R Z5801 u127 127),Z2183,Z2183⟩,⟨(R u60 Z3009 60),Z6887,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u60 Z3065 60) 64),Z6967,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4347,Z7582,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1420 60),(R (R Z5273 u100 100) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2219,(R (R Z5859 u120 120) u127 127),Z2219,Z2219⟩⟩,⟨⟨Z165,Z3458,Z7132,Z165⟩,⟨Z934,Z4654,Z7739,Z934⟩,⟨(R u29 Z1557 29),(R (R Z5411 u84 84) u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2336 45),(R Z6310 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z367 8),Z3672,Z7318,(R u8 Z367 8)⟩,⟨Z1135,(R Z4994 u103 103),Z1135,Z1135⟩,⟨Z1824,(R Z5571 u127 127),Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6722,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z543,Z4087,(R Z7448 u80 80),Z543⟩,⟨Z1307,Z5139,Z1307,Z1307⟩,⟨(R u8 Z2034 8),(R Z5698 u120 120),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2797,Z6818,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3216 64),Z7025,(R u1 Z38 1)⟩,⟨(R Z721 u80 80),Z4450,Z7636,(R Z721 u80 80)⟩,⟨Z1451,(R Z5316 u84 84),Z1451,Z1451⟩,⟨Z2241,Z6002,Z2241,Z2241⟩⟩,⟨⟨Z247,Z3505,Z7177,Z247⟩,⟨Z993,(R (R Z4719 u120 120) u127 127),Z7777,Z993⟩,⟨Z1637,Z5457,Z1637,Z1637⟩,⟨(R u45 Z2386 45),Z6370,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3721,Z7377,(R u65 Z440 65)⟩,⟨Z1169,(R Z5029 u103 103),Z1169,Z1169⟩,⟨Z1840,(R Z5607 u127 127),Z1840,Z1840⟩,⟨(R u49 Z2579 49),Z6746,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z562,Z4146,(R Z7471 u80 80),Z562⟩,⟨Z1345,(R (R Z5168 u103 103) u120 120),Z1345,Z1345⟩,⟨(R u45 Z2084 45),(R Z5742 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2849 64),Z6840,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,(R Z7076 u80 80),(R u65 Z70 65)⟩,⟨(R u8 Z779 8),Z4518,Z7667,(R u8 Z779 8)⟩,⟨(R u93 Z1484 93),(R Z5341 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2269,Z6106,Z2269,Z2269⟩⟩,⟨⟨(R Z297 u72 72),Z3566,Z7231,(R Z297 u72 72)⟩,⟨Z1009,Z4928,Z7819,Z1009⟩,⟨Z1712,(R Z5498 u127 127),Z1712,Z1712⟩,⟨Z2466,Z6470,Z2466,Z2466⟩⟩,⟨⟨Z489,Z3794,(R Z7408 u80 80),Z489⟩,⟨Z1197,(R Z5065 u103 103),Z1197,Z1197⟩,⟨Z1951,(R Z5634 u120 120),Z1951,Z1951⟩,⟨Z2628,Z6774,Z2628,Z2628⟩⟩,⟨⟨Z578,Z4202,Z7496,Z578⟩,⟨Z1374,(R (R Z5207 u84 84) u127 127),Z1374,Z1374⟩,⟨Z2162,(R (R Z5770 u100 100) u120 120),Z2162,Z2162⟩,⟨(R u113 Z2934 113),Z6864,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,Z7098,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4568 u100 100),Z7699,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5369 u84 84) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),(R Z6234 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3615,Z7285,(R (R Z350 u72 72) u103 103)⟩,⟨Z1111,(R Z4962 u120 120),Z1111,Z1111⟩,⟨Z1774,(R Z5531 u127 127),Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z6602,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z510,Z3883,(R Z7428 u80 80),Z510⟩,⟨(R u8 Z1218 8),Z5104,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1975,(R Z5666 u100 100),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6794,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z600,(R Z4254 u84 84),Z7539,Z600⟩,⟨Z1402,(R Z5243 u120 120),Z1402,Z1402⟩,⟨Z2189,(R Z5810 u127 127),Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6902 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u60 Z3069 60) 64),Z6984,(R u65 Z25 65)⟩,⟨Z682,Z4370,Z7597,Z682⟩,⟨Z1425,(R Z5286 u103 103),Z1425,Z1425⟩,⟨Z2224,Z5954,Z2224,Z2224⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3464,Z7145,(R (R Z191 u84 84) u100 100)⟩,⟨Z960,(R Z4679 u120 120),Z7746,Z960⟩,⟨(R u29 Z1567 29),Z5426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6326 u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u8 Z371 8),Z3680,Z7332,(R u8 Z371 8)⟩,⟨Z1140,Z5007,Z1140,Z1140⟩,⟨Z1828,(R Z5580 u127 127),Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6726,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z547,(R Z4107 u120 120),(R Z7455 u80 80),Z547⟩,⟨Z1323,(R Z5144 u120 120),Z1323,Z1323⟩,⟨Z2042,(R (R Z5713 u100 100) u120 120),Z2042,Z2042⟩,⟨(R (R Z2835 u120 120) u127 127),Z6822,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 (R u60 Z3271 60) 64),Z7054,(R u1 Z42 1)⟩,⟨Z745,(R Z4467 u127 127),Z7643,Z745⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5322 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2246,Z6022,Z2246,Z2246⟩⟩,⟨⟨(R u8 Z262 8),Z3527,(R Z7189 u80 80),(R u8 Z262 8)⟩,⟨Z997,Z4906,Z7789,Z997⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5464 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2396 45),Z6406,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z459,Z3735,Z7383,Z459⟩,⟨Z1177,Z5036,Z1177,Z1177⟩,⟨(R u109 Z1906 109),(R Z5612 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),Z6753,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z566,(R Z4158 u103 103),(R Z7476 u80 80),Z566⟩,⟨Z1349,(R Z5174 u120 120),Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R (R Z5753 u100 100) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2853,Z6846,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3341,Z7082,(R u1 Z90 1)⟩,⟨(R u8 Z785 8),(R Z4538 u120 120),Z7673,(R u8 Z785 8)⟩,⟨(R u93 Z1489 93),(R (R Z5351 u84 84) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2291 u124 124),Z6122,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u8 Z302 8),Z3574,Z7251,(R u8 Z302 8)⟩,⟨Z1042,(R Z4939 u84 84),Z7825,Z1042⟩,⟨Z1737,Z5509,Z1737,Z1737⟩,⟨(R (R Z2484 u80 80) u128 128),Z6486,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z498,Z3818,(R Z7414 u80 80),Z498⟩,⟨Z1201,(R Z5069 u120 120),Z1201,Z1201⟩,⟨Z1957,(R Z5643 u120 120),Z1957,Z1957⟩,⟨Z2647,(R Z6780 u80 80),Z2647,Z2647⟩⟩,⟨⟨Z582,Z4210,Z7504,Z582⟩,⟨Z1382,(R Z5221 u127 127),Z1382,Z1382⟩,⟨Z2171,(R (R Z5778 u100 100) u127 127),Z2171,Z2171⟩,⟨(R u126 Z2979 126),Z6869,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3422,Z7110,(R u65 Z128 65)⟩,⟨Z883,(R (R Z4588 u100 100) u127 127),Z7710,Z883⟩,⟨(R u93 Z1529 93),(R (R Z5377 u84 84) u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2318 109),Z6262,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u8 Z355 8),Z3637,(R Z7296 u80 80),(R u8 Z355 8)⟩,⟨Z1117,(R Z4971 u103 103),Z1117,Z1117⟩,⟨Z1791,(R Z5541 u127 127),Z1791,Z1791⟩,⟨(R u113 Z2516 113),Z6666,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z517,Z4051,(R Z7432 u80 80),Z517⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5117 u100 100),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1987,Z5674,Z1987,Z1987⟩,⟨Z2757,Z6799,Z2757,Z2757⟩⟩,⟨⟨Z607,(R (R Z4274 u84 84) u100 100),Z7543,Z607⟩,⟨Z1407,Z5252,Z1407,Z1407⟩,⟨Z2204,(R Z5823 u103 103),Z2204,Z2204⟩,⟨(R Z3051 u127 127),(R Z6934 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u60 Z3076 60),Z7002,(R u65 Z29 65)⟩,⟨Z693,Z4386,Z7612,Z693⟩,⟨(R u60 Z1429 60),(R Z5294 u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2231,(R Z5970 u80 80),Z2231,Z2231⟩⟩,⟨⟨(R u1 Z195 1),Z3489,Z7152,(R u1 Z195 1)⟩,⟨(R Z983 u84 84),(R Z4694 u120 120),Z7757,(R Z983 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5433 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),(R Z6342 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z375 8),Z3707,Z7346,(R u8 Z375 8)⟩,⟨Z1145,(R Z5015 u100 100),Z1145,Z1145⟩,⟨Z1832,(R Z5594 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z6735,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z554,Z4123,(R Z7461 u80 80),Z554⟩,⟨Z1330,(R Z5150 u100 100),Z1330,Z1330⟩,⟨(R u8 Z2046 8),(R Z5727 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2841,Z6827,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 (R u60 Z3282 60) 64),Z7061,(R u65 Z62 65)⟩,⟨Z750,(R Z4498 u120 120),Z7653,Z750⟩,⟨(R u29 Z1469 29),(R Z5329 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2251,Z6046,Z2251,Z2251⟩⟩,⟨⟨Z282,Z3533,(R Z7194 u80 80),Z282⟩,⟨Z1001,Z4915,Z7803,Z1001⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5469 u100 100) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),Z6422,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z475,Z3741,(R Z7399 u80 80),Z475⟩,⟨Z1181,(R Z5043 u120 120),Z1181,Z1181⟩,⟨Z1937,Z5620,Z1937,Z1937⟩,⟨(R u113 Z2604 113),Z6762,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z570,Z4168,(R Z7486 u80 80),Z570⟩,⟨Z1356,(R Z5186 u127 127),Z1356,Z1356⟩,⟨Z2150,(R (R Z5757 u100 100) u120 120),Z2150,Z2150⟩,⟨(R u64 Z2857 64),Z6851,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,Z7086,(R u1 Z100 1)⟩,⟨Z790,(R Z4551 u127 127),Z7682,Z790⟩,⟨(R u93 Z1494 93),(R Z5358 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z6138,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z314,Z3579,Z7260,Z314⟩,⟨(R u93 Z1083 93),(R Z4946 u84 84),Z7838,(R u93 Z1083 93)⟩,⟨(R Z1760 u100 100),Z5516,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2491 49),Z6542,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z502,Z3854,(R Z7418 u80 80),Z502⟩,⟨Z1205,(R Z5081 u84 84),Z1205,Z1205⟩,⟨Z1963,Z5654,Z1963,Z1963⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6784 u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z586,Z4218,Z7509,Z586⟩,⟨Z1389,Z5229,Z1389,Z1389⟩,⟨Z2178,(R Z5791 u103 103),Z2178,Z2178⟩,⟨(R Z2996 u124 124),Z6875,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3433,Z7115,(R u8 Z146 8)⟩,⟨Z907,(R Z4627 u103 103),Z7719,Z907⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5392 u84 84) u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2324 109),Z6286,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u8 Z359 8),Z3644,(R Z7301 u80 80),(R u8 Z359 8)⟩,⟨Z1122,Z4979,Z1122,Z1122⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5550 u100 100) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2521 113),Z6694,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z528,(R Z4058 u84 84),(R Z7437 u80 80),Z528⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5121,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1998,(R Z5682 u103 103),Z1998,Z1998⟩,⟨(R u126 Z2777 126),Z6806,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4300 u84 84) u120 120),Z7552,(R Z614 u80 80)⟩,⟨Z1411,Z5259,Z1411,Z1411⟩,⟨Z2210,(R (R Z5831 u103 103) u127 127),Z2210,Z2210⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6940 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3062 60),Z6951,(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4326,Z7572,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1416,(R Z5267 u127 127),Z1416,Z1416⟩,⟨Z2215,(R (R Z5849 u120 120) u127 127),Z2215,Z2215⟩⟩,⟨⟨(R u8 Z159 8),Z3454,Z7129,(R u8 Z159 8)⟩,⟨(R Z931 u84 84),(R (R Z4647 u103 103) u127 127),Z7734,(R Z931 u84 84)⟩,⟨(R u29 Z1554 29),(R (R Z5404 u84 84) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),(R Z6303 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z364 8),Z3653,Z7308,(R u8 Z364 8)⟩,⟨Z1132,(R Z4990 u127 127),Z1132,Z1132⟩,⟨Z1821,(R (R Z5565 u103 103) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2526 49),Z6718,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z536,(R Z4083 u100 100),(R Z7445 u80 80),Z536⟩,⟨(R u93 Z1292 93),Z5132,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2031,Z5693,Z2031,Z2031⟩,⟨Z2787,Z6812,Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z35,(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7016,Z35⟩,⟨(R Z718 u80 80),(R Z4418 u127 127),Z7625,(R Z718 u80 80)⟩,⟨Z1440,(R Z5306 u127 127),Z1440,Z1440⟩,⟨Z2238,Z5990,Z2238,Z2238⟩⟩,⟨⟨(R u65 Z232 65),Z3498,Z7165,(R u65 Z232 65)⟩,⟨Z990,(R Z4707 u127 127),Z7771,Z990⟩,⟨(R Z1604 u127 127),Z5448,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2383 45),Z6358,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z406,Z3716,Z7364,Z406⟩,⟨Z1155,Z5024,Z1155,Z1155⟩,⟨Z1837,Z5601,Z1837,Z1837⟩,⟨Z2575,Z6741,Z2575,Z2575⟩⟩,⟨⟨Z559,Z4139,(R Z7468 u80 80),Z559⟩,⟨Z1342,Z5160,Z1342,Z1342⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R Z5737 u127 127),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120)⟩,⟨Z2846,Z6834,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3326,(R Z7073 u80 80),(R u65 Z67 65)⟩,⟨(R Z774 u80 80),(R Z4512 u127 127),Z7661,(R Z774 u80 80)⟩,⟨(R u29 Z1476 29),(R (R Z5336 u84 84) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2258 60),Z6070,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z294 u72 72),Z3543,Z7203,(R Z294 u72 72)⟩,⟨Z1006,Z4923,Z7810,Z1006⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5484 u103 103) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u64 Z2454 64),Z6454,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z485,Z3763,(R Z7404 u80 80),Z485⟩,⟨Z1193,Z5061,Z1193,Z1193⟩,⟨Z1947,(R (R Z5631 u103 103) u127 127),Z1947,Z1947⟩,⟨(R u113 Z2615 113),Z6769,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z575,(R Z4190 u84 84),Z7493,Z575⟩,⟨Z1368,(R (R Z5198 u84 84) u100 100),Z1368,Z1368⟩,⟨Z2158,(R (R (R Z5764 u100 100) u103 103) u120 120),Z2158,Z2158⟩,⟨(R u113 Z2921 113),Z6859,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3395,Z7092,(R u65 Z115 65)⟩,⟨(R u8 Z797 8),(R (R Z4560 u100 100) u103 103),Z7691,(R u8 Z797 8)⟩,⟨(R u29 Z1502 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2304 45),Z6162,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3595,Z7278,(R Z347 u72 72)⟩,⟨Z1106,(R Z4956 u100 100),Z1106,Z1106⟩,⟨Z1770,Z5526,Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z6578,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z507,Z3875,(R Z7425 u80 80),Z507⟩,⟨Z1214,Z5097,Z1214,Z1214⟩,⟨Z1972,(R Z5662 u127 127),Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R Z6789 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z594,(R Z4240 u120 120),Z7525,Z594⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨Z2184,(R Z5803 u120 120),Z2184,Z2184⟩,⟨Z3018,Z6889,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3066 60),Z6971,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4354 u120 120),Z7583,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1422 60),(R (R Z5276 u100 100) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2220,(R (R Z5865 u120 120) u127 127),Z2220,Z2220⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3460,Z7137,(R (R Z188 u72 72) u84 84)⟩,⟨Z936,(R Z4659 u120 120),Z7741,Z936⟩,⟨(R u29 Z1564 29),(R (R (R Z5414 u84 84) u120 120) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R Z6314 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z368 8),Z3674,Z7320,(R u8 Z368 8)⟩,⟨Z1136,Z4997,Z1136,Z1136⟩,⟨Z1825,(R Z5573 u120 120),Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6723,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z544,Z4095,(R Z7451 u80 80),Z544⟩,⟨Z1315,(R Z5140 u103 103),Z1315,Z1315⟩,⟨(R u8 Z2037 8),(R Z5701 u127 127),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2807,Z6819,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3237,Z7029,(R u1 Z39 1)⟩,⟨Z722,(R Z4454 u120 120),Z7637,Z722⟩,⟨(R Z1460 u84 84),(R (R Z5317 u84 84) u100 100),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2242,Z6006,Z2242,Z2242⟩⟩,⟨⟨(R u8 Z251 8),Z3506,Z7181,(R u8 Z251 8)⟩,⟨Z994,(R (R Z4720 u120 120) u127 127),Z7780,Z994⟩,⟨Z1643,Z5459,Z1643,Z1643⟩,⟨(R u45 Z2393 45),Z6374,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3722,Z7378,(R u65 Z441 65)⟩,⟨Z1172,(R Z5031 u103 103),Z1172,Z1172⟩,⟨(R u45 Z1873 45),(R Z5608 u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2587 49),Z6748,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z563,Z4147,(R Z7472 u80 80),Z563⟩,⟨Z1346,(R (R Z5171 u103 103) u127 127),Z1346,Z1346⟩,⟨(R u109 Z2110 109),(R Z5743 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2850,Z6841,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,(R Z7077 u80 80),(R u65 Z71 65)⟩,⟨(R u8 Z782 8),(R Z4523 u103 103),Z7668,(R u8 Z782 8)⟩,⟨(R u93 Z1485 93),(R (R Z5342 u84 84) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,(R Z6110 u80 80),Z2275,Z2275⟩⟩,⟨⟨Z298,Z3568,Z7241,Z298⟩,⟨Z1011,(R Z4929 u103 103),Z7820,Z1011⟩,⟨Z1723,(R Z5499 u120 120),Z1723,Z1723⟩,⟨Z2472,Z6478,Z2472,Z2472⟩⟩,⟨⟨Z492,Z3799,(R Z7409 u80 80),Z492⟩,⟨Z1198,Z5066,Z1198,Z1198⟩,⟨Z1953,(R Z5637 u127 127),Z1953,Z1953⟩,⟨(R u60 Z2639 60),Z6775,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z579,Z4203,Z7501,Z579⟩,⟨Z1377,(R Z5212 u100 100),Z1377,Z1377⟩,⟨Z2164,(R (R Z5773 u100 100) u127 127),Z2164,Z2164⟩,⟨Z2946,Z6865,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3413,Z7100,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4575 u100 100) u120 120),Z7703,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z5372 u84 84) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),Z6238,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3620,(R Z7293 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1113,(R Z4965 u127 127),Z1113,Z1113⟩,⟨Z1787,(R Z5534 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2513 113),Z6606,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z511,Z3884,(R Z7429 u80 80),Z511⟩,⟨(R u8 Z1220 8),Z5110,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1976,(R Z5667 u100 100),Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z6795,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z601,(R Z4258 u84 84),Z7540,Z601⟩,⟨Z1403,(R Z5246 u127 127),Z1403,Z1403⟩,⟨Z2197,(R (R Z5813 u120 120) u127 127),Z2197,Z2197⟩,⟨(R (R Z3048 u124 124) u127 127),Z6915,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u60 Z3070 60) 64),Z6992,(R u65 Z26 65)⟩,⟨Z684,Z4374,Z7599,Z684⟩,⟨(R u60 Z1426 60),(R Z5287 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2225,Z5958,Z2225,Z2225⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3465,Z7146,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z962,(R Z4680 u120 120),Z7748,Z962⟩,⟨(R u29 Z1568 29),(R Z5427 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2359 109),(R Z6334 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z372 8),Z3682,Z7335,(R u8 Z372 8)⟩,⟨Z1142,(R Z5008 u120 120),Z1142,Z1142⟩,⟨Z1829,(R (R Z5583 u120 120) u127 127),Z1829,Z1829⟩,⟨(R u113 Z2551 113),Z6729,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z548,(R Z4118 u127 127),(R Z7456 u80 80),Z548⟩,⟨Z1327,(R Z5147 u127 127),Z1327,Z1327⟩,⟨(R u8 Z2043 8),(R (R Z5716 u100 100) u127 127),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6823,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3272 64),Z7056,(R u1 Z43 1)⟩,⟨Z746,Z4471,Z7645,Z746⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5323 u84 84) u120 120),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2248 60),Z6030,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u8 Z263 8),Z3528,(R Z7190 u80 80),(R u8 Z263 8)⟩,⟨Z998,Z4907,Z7797,Z998⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5466 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2397 45),Z6410,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z463,Z3737,Z7386,Z463⟩,⟨Z1178,Z5037,Z1178,Z1178⟩,⟨(R Z1920 u103 103),(R (R Z5613 u100 100) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),Z6757,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z567,(R Z4159 u103 103),(R Z7477 u80 80),Z567⟩,⟨Z1353,(R Z5179 u120 120),Z1353,Z1353⟩,⟨Z2133,(R Z5754 u100 100),Z2133,Z2133⟩,⟨(R u64 Z2854 64),Z6848,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,Z7083,(R u1 Z91 1)⟩,⟨(R u8 Z786 8),(R Z4539 u120 120),Z7674,(R u8 Z786 8)⟩,⟨(R u93 Z1490 93),(R Z5352 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6126,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨(R u8 Z308 8),Z3575,Z7255,(R u8 Z308 8)⟩,⟨(R u29 Z1044 29),(R Z4940 u84 84),Z7833,(R u29 Z1044 29)⟩,⟨Z1755,Z5510,Z1755,Z1755⟩,⟨(R (R Z2485 u80 80) u128 128),Z6487,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z499,Z3823,(R Z7415 u80 80),Z499⟩,⟨Z1202,(R Z5072 u127 127),Z1202,Z1202⟩,⟨Z1960,(R Z5646 u127 127),Z1960,Z1960⟩,⟨(R u60 Z2648 60),(R Z6781 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z583,Z4211,Z7505,Z583⟩,⟨Z1383,Z5222,Z1383,Z1383⟩,⟨Z2173,(R (R Z5779 u100 100) u120 120),Z2173,Z2173⟩,⟨(R u126 Z2989 126),Z6870,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3424,Z7111,(R u65 Z129 65)⟩,⟨Z894,(R Z4591 u103 103),Z7712,Z894⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5378 u84 84) u100 100) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2319 109),Z6266,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u8 Z356 8),Z3639,(R Z7298 u80 80),(R u8 Z356 8)⟩,⟨Z1118,Z4974,Z1118,Z1118⟩,⟨Z1811,(R Z5542 u100 100),Z1811,Z1811⟩,⟨(R u113 Z2517 113),Z6681,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z518,Z4052,(R Z7434 u80 80),Z518⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5118,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1989,(R Z5676 u120 120),Z1989,Z1989⟩,⟨(R u126 Z2768 126),Z6800,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z611,(R (R Z4275 u84 84) u100 100),Z7544,Z611⟩,⟨Z1408,Z5253,Z1408,Z1408⟩,⟨Z2205,(R (R Z5824 u103 103) u120 120),Z2205,Z2205⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6935 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u45 (R u29 Z3121 29) 45),Z7003,(R u65 Z30 65)⟩,⟨Z694,(R Z4392 u103 103),Z7613,Z694⟩,⟨Z1430,(R Z5297 u127 127),Z1430,Z1430⟩,⟨Z2232,Z5974,Z2232,Z2232⟩⟩,⟨⟨Z218,Z3491,Z7153,Z218⟩,⟨(R Z984 u84 84),(R Z4695 u120 120),Z7759,(R Z984 u84 84)⟩,⟨(R u93 Z1582 93),Z5438,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6343 u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u8 Z376 8),Z3708,Z7351,(R u8 Z376 8)⟩,⟨Z1146,(R Z5016 u100 100),Z1146,Z1146⟩,⟨Z1833,(R Z5597 u127 127),Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6736,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z555,Z4124,(R Z7462 u80 80),Z555⟩,⟨Z1333,(R Z5152 u100 100),Z1333,Z1333⟩,⟨(R u8 Z2048 8),(R (R Z5728 u103 103) u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u64 Z2842 64),Z6829,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u60 Z3283 60) 64),(R Z7068 u80 80),(R u65 Z63 65)⟩,⟨Z768,(R Z4499 u120 120),Z7654,Z768⟩,⟨(R u29 Z1470 29),(R (R Z5330 u84 84) u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2252 60),Z6054,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z290,Z3536,(R Z7195 u80 80),Z290⟩,⟨Z1002,Z4916,Z7804,Z1002⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5472 u100 100) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z6426,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z478,Z3756,(R Z7400 u80 80),Z478⟩,⟨Z1182,(R Z5047 u120 120),Z1182,Z1182⟩,⟨Z1942,(R Z5621 u120 120),Z1942,Z1942⟩,⟨(R u113 Z2605 113),(R Z6764 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z571,(R Z4174 u120 120),Z7489,Z571⟩,⟨Z1357,(R (R Z5189 u120 120) u127 127),Z1357,Z1357⟩,⟨Z2151,(R (R Z5760 u100 100) u127 127),Z2151,Z2151⟩,⟨(R u64 Z2858 64),Z6854,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3366,Z7087,(R u1 Z101 1)⟩,⟨(R u8 Z791 8),(R Z4552 u127 127),Z7683,(R u8 Z791 8)⟩,⟨(R u93 Z1496 93),(R (R Z5359 u84 84) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6142,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z315,Z3589,Z7263,Z315⟩,⟨Z1091,(R Z4947 u84 84),Z7844,Z1091⟩,⟨(R Z1761 u100 100),(R Z5517 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2505 49),Z6546,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z503,Z3858,(R Z7419 u80 80),Z503⟩,⟨(R u8 Z1207 8),(R Z5083 u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1966,Z5656,Z1966,Z1966⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),(R Z6785 u80 80),(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z588,Z4219,Z7510,Z588⟩,⟨Z1390,Z5230,Z1390,Z1390⟩,⟨Z2179,(R (R Z5795 u103 103) u127 127),Z2179,Z2179⟩,⟨Z2999,Z6876,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3434,Z7116,(R u8 Z147 8)⟩,⟨Z908,(R (R Z4634 u103 103) u120 120),Z7721,Z908⟩,⟨(R u93 Z1534 93),(R (R (R Z5393 u84 84) u103 103) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),(R Z6294 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z360 8),Z3647,(R Z7302 u80 80),(R u8 Z360 8)⟩,⟨Z1124,Z4980,Z1124,Z1124⟩,⟨(R Z1815 u100 100),(R Z5558 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2522,Z6713,Z2522,Z2522⟩⟩,⟨⟨Z531,Z4062,(R Z7438 u80 80),Z531⟩,⟨Z1254,Z5122,Z1254,Z1254⟩,⟨Z1999,(R (R Z5683 u103 103) u120 120),Z1999,Z1999⟩,⟨(R u126 Z2778 126),Z6807,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z615,(R (R Z4310 u84 84) u127 127),Z7555,Z615⟩,⟨Z1412,(R Z5260 u103 103),Z1412,Z1412⟩,⟨Z2211,(R (R (R Z5834 u103 103) u120 120) u127 127),Z2211,Z2211⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6941 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u60 Z3063 60) 64),Z6957,(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4331 u100 100),Z7574,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1417 60),(R (R Z5269 u100 100) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2217,(R Z5853 u120 120),Z2217,Z2217⟩⟩,⟨⟨(R u8 Z160 8),Z3455,Z7130,(R u8 Z160 8)⟩,⟨(R Z932 u84 84),(R (R Z4648 u103 103) u127 127),Z7735,(R Z932 u84 84)⟩,⟨(R u29 Z1555 29),(R (R Z5407 u84 84) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),(R Z6306 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z365 8),Z3656,Z7312,(R u8 Z365 8)⟩,⟨Z1133,Z4991,Z1133,Z1133⟩,⟨Z1822,Z5567,Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6719,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z537,(R Z4084 u100 100),(R Z7446 u80 80),Z537⟩,⟨(R u93 Z1293 93),(R Z5134 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2032,(R Z5694 u120 120),Z2032,Z2032⟩,⟨Z2795,Z6813,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7017,(R u1 Z36 1)⟩,⟨(R Z719 u80 80),(R Z4420 u127 127),Z7634,(R Z719 u80 80)⟩,⟨Z1442,(R (R Z5309 u120 120) u127 127),Z1442,Z1442⟩,⟨Z2239,Z5994,Z2239,Z2239⟩⟩,⟨⟨(R u65 Z233 65),Z3500,Z7168,(R u65 Z233 65)⟩,⟨Z991,(R Z4708 u127 127),Z7774,Z991⟩,⟨Z1606,(R Z5450 u120 120),Z1606,Z1606⟩,⟨(R u45 Z2384 45),Z6362,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3718,Z7372,(R u1 Z408 1)⟩,⟨Z1158,(R Z5025 u120 120),Z1158,Z1158⟩,⟨Z1838,Z5603,Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z6742,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z560,Z4142,(R Z7469 u80 80),Z560⟩,⟨Z1343,(R Z5161 u120 120),Z1343,Z1343⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5738,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2847,Z6837,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R Z7074 u80 80),(R u65 Z68 65)⟩,⟨Z776,(R Z4515 u100 100),Z7662,Z776⟩,⟨(R u29 Z1477 29),(R (R Z5339 u84 84) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2261 60),Z6078,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R Z295 u72 72),Z3563,Z7207,(R Z295 u72 72)⟩,⟨Z1007,Z4926,Z7813,Z1007⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5487 u103 103) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2455 64),Z6458,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z486,Z3767,(R Z7405 u80 80),Z486⟩,⟨Z1195,Z5062,Z1195,Z1195⟩,⟨Z1948,Z5632,Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z6772,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z576,Z4194,Z7494,Z576⟩,⟨Z1369,(R (R Z5200 u84 84) u103 103),Z1369,Z1369⟩,⟨Z2159,(R (R (R Z5767 u100 100) u103 103) u127 127),Z2159,Z2159⟩,⟨(R u113 Z2927 113),Z6861,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3397,Z7093,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4563 u100 100),Z7695,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5366 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),Z6186,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3613,Z7279,(R (R Z348 u72 72) u103 103)⟩,⟨Z1107,Z4957,Z1107,Z1107⟩,⟨Z1772,Z5527,Z1772,Z1772⟩,⟨(R u113 Z2510 113),Z6586,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z508,Z3880,(R Z7426 u80 80),Z508⟩,⟨(R u8 Z1215 8),(R Z5098 u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1973,(R Z5663 u100 100),Z1973,Z1973⟩,⟨(R u113 Z2708 113),(R Z6791 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z595,(R Z4250 u127 127),Z7531,Z595⟩,⟨Z1396,(R Z5237 u100 100),Z1396,Z1396⟩,⟨Z2185,(R Z5806 u127 127),Z2185,Z2185⟩,⟨Z3045,Z6893,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3067 60),Z6974,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4355 u120 120),Z7591,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1423 60),(R Z5281 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2222,Z5883,Z2222,Z2222⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3462,Z7138,(R (R Z189 u72 72) u100 100)⟩,⟨Z941,(R Z4670 u127 127),Z7742,Z941⟩,⟨(R u29 Z1565 29),Z5420,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),(R Z6318 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z369 8),Z3675,Z7326,(R u8 Z369 8)⟩,⟨Z1137,(R Z4998 u120 120),Z1137,Z1137⟩,⟨Z1826,(R Z5576 u127 127),Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6724,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z545,Z4099,(R Z7453 u80 80),Z545⟩,⟨Z1321,Z5141,Z1321,Z1321⟩,⟨(R u8 Z2039 8),(R (R Z5704 u120 120) u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2810,Z6820,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R u60 Z3269 60) 64),Z7039,(R u1 Z40 1)⟩,⟨Z724,(R Z4455 u120 120),Z7639,Z724⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5320 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2244,Z6014,Z2244,Z2244⟩⟩,⟨⟨Z257,Z3510,Z7183,Z257⟩,⟨Z995,Z4904,Z7782,Z995⟩,⟨(R Z1653 u80 80),(R Z5460 u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2394 45),Z6378,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3724,Z7379,(R u65 Z446 65)⟩,⟨Z1173,(R (R Z5032 u103 103) u120 120),Z1173,Z1173⟩,⟨(R u45 Z1886 45),(R Z5610 u100 100),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2588 49),(R Z6749 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z564,(R Z4151 u100 100),(R Z7474 u80 80),Z564⟩,⟨Z1347,Z5172,Z1347,Z1347⟩,⟨(R u109 Z2116 109),(R Z5746 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2851 64),Z6842,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨Z88,Z3337,(R Z7078 u80 80),Z88⟩,⟨Z783,Z4527,Z7669,Z783⟩,⟨(R u93 Z1486 93),(R Z5345 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2281,Z6114,Z2281,Z2281⟩⟩,⟨⟨(R Z299 u72 72),Z3570,Z7248,(R Z299 u72 72)⟩,⟨Z1014,(R Z4933 u120 120),Z7821,Z1014⟩,⟨Z1735,(R Z5502 u127 127),Z1735,Z1735⟩,⟨(R Z2482 u128 128),Z6482,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z496,Z3800,(R Z7411 u80 80),Z496⟩,⟨Z1199,Z5067,Z1199,Z1199⟩,⟨Z1954,(R Z5639 u120 120),Z1954,Z1954⟩,⟨(R u60 Z2645 60),Z6777,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z580,Z4206,Z7502,Z580⟩,⟨Z1380,Z5217,Z1380,Z1380⟩,⟨Z2165,(R Z5774 u100 100),Z2165,Z2165⟩,⟨(R u60 Z2962 60),Z6866,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,Z7101,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4576 u100 100) u120 120),Z7705,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5375 u84 84) u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),Z6242,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3632,(R Z7294 u80 80),(R Z352 u103 103)⟩,⟨Z1114,Z4968,Z1114,Z1114⟩,⟨Z1788,Z5537,Z1788,Z1788⟩,⟨(R u113 Z2514 113),Z6614,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z512,Z3885,(R Z7430 u80 80),Z512⟩,⟨(R u8 Z1221 8),(R Z5111 u120 120),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1983,(R (R Z5668 u100 100) u120 120),Z1983,Z1983⟩,⟨Z2734,Z6797,Z2734,Z2734⟩⟩,⟨⟨Z605,(R Z4262 u84 84),Z7541,Z605⟩,⟨Z1405,Z5247,Z1405,Z1405⟩,⟨Z2198,(R (R Z5819 u103 103) u120 120),Z2198,Z2198⟩,⟨(R Z3049 u124 124),(R Z6932 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u60 Z3071 60) 64),Z6994,(R u65 Z27 65)⟩,⟨Z686,Z4378,Z7606,Z686⟩,⟨Z1427,(R (R Z5288 u103 103) u120 120),Z1427,Z1427⟩,⟨Z2229,Z5962,Z2229,Z2229⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3467,Z7148,(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z979,(R Z4691 u127 127),Z7749,Z979⟩,⟨(R u29 Z1569 29),(R Z5430 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2360 109),(R Z6338 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z373 8),Z3684,Z7341,(R u8 Z373 8)⟩,⟨Z1143,(R Z5011 u127 127),Z1143,Z1143⟩,⟨Z1830,Z5587,Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R Z6733 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z550,(R Z4119 u127 127),(R Z7457 u80 80),Z550⟩,⟨Z1328,(R Z5148 u100 100),Z1328,Z1328⟩,⟨Z2044,(R Z5721 u120 120),Z2044,Z2044⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6824,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3273 64),Z7059,(R u1 Z44 1)⟩,⟨Z747,(R Z4475 u100 100),Z7646,Z747⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5326 u84 84) u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2249,Z6034,Z2249,Z2249⟩⟩,⟨⟨Z267,Z3530,(R Z7191 u80 80),Z267⟩,⟨Z999,Z4910,Z7798,Z999⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5467 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2398 45),Z6414,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z471,Z3738,Z7390,Z471⟩,⟨Z1179,(R Z5038 u120 120),Z1179,Z1179⟩,⟨Z1924,(R (R Z5616 u100 100) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z6758,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z568,Z4163,(R Z7481 u80 80),Z568⟩,⟨Z1354,(R Z5182 u127 127),Z1354,Z1354⟩,⟨Z2136,(R Z5755 u100 100),Z2136,Z2136⟩,⟨(R u64 Z2855 64),Z6849,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,Z7084,(R u1 Z92 1)⟩,⟨(R u8 Z788 8),(R Z4540 u120 120),Z7678,(R u8 Z788 8)⟩,⟨(R u93 Z1491 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6130,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩⟩,⟨⟨(R u8 Z309 8),Z3577,Z7258,(R u8 Z309 8)⟩,⟨(R u93 Z1070 93),(R Z4941 u84 84),Z7834,(R u93 Z1070 93)⟩,⟨Z1756,(R Z5513 u103 103),Z1756,Z1756⟩,⟨(R (R Z2486 u80 80) u128 128),Z6534,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z500,Z3830,(R Z7416 u80 80),Z500⟩,⟨Z1203,(R Z5073 u84 84),Z1203,Z1203⟩,⟨Z1961,(R (R Z5649 u120 120) u127 127),Z1961,Z1961⟩,⟨Z2651,(R Z6782 u80 80),Z2651,Z2651⟩⟩,⟨⟨Z584,(R Z4215 u100 100),Z7506,Z584⟩,⟨Z1386,Z5223,Z1386,Z1386⟩,⟨Z2176,(R (R Z5782 u100 100) u127 127),Z2176,Z2176⟩,⟨(R u126 Z2990 126),Z6872,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3427,Z7112,(R u65 Z130 65)⟩,⟨Z898,Z4595,Z7716,Z898⟩,⟨(R u93 Z1531 93),(R (R (R Z5381 u84 84) u100 100) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z6270,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z357 8),Z3641,(R Z7299 u80 80),(R u8 Z357 8)⟩,⟨Z1119,(R Z4975 u120 120),Z1119,Z1119⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5543 u100 100) u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2518 113),Z6682,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z519,Z4055,(R Z7435 u80 80),Z519⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5119 u103 103),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1994,(R Z5679 u127 127),Z1994,Z1994⟩,⟨(R u126 Z2769 126),Z6801,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4276 u84 84) u100 100),Z7546,(R Z612 u80 80)⟩,⟨Z1409,(R Z5254 u120 120),Z1409,Z1409⟩,⟨Z2207,(R (R Z5827 u103 103) u127 127),Z2207,Z2207⟩,⟨(R u60 Z3054 60),(R Z6938 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u126 Z3202 126),Z7004,(R u65 Z31 65)⟩,⟨Z695,Z4399,Z7614,Z695⟩,⟨(R u60 Z1431 60),(R Z5299 u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2235,Z5978,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z221 65),Z3493,Z7154,(R u65 Z221 65)⟩,⟨(R Z985 u84 84),(R Z4696 u120 120),Z7761,(R Z985 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5439 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z6350,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z377 8),Z3710,Z7355,(R u8 Z377 8)⟩,⟨Z1147,(R (R Z5017 u100 100) u120 120),Z1147,Z1147⟩,⟨Z1834,(R Z5598 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6737,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z556,(R Z4126 u84 84),(R Z7463 u80 80),Z556⟩,⟨Z1335,(R (R Z5153 u100 100) u120 120),Z1335,Z1335⟩,⟨(R u8 Z2049 8),(R (R Z5731 u103 103) u127 127),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2843,Z6831,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,(R Z7069 u80 80),(R u65 Z64 65)⟩,⟨(R Z771 u80 80),(R Z4500 u120 120),Z7656,(R Z771 u80 80)⟩,⟨(R u29 Z1472 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2254 60),Z6058,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z291,Z3538,(R Z7197 u80 80),Z291⟩,⟨Z1003,(R Z4917 u120 120),Z7806,Z1003⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5476,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6434,Z2435,Z2435⟩⟩,⟨⟨Z480,Z3758,(R Z7401 u80 80),Z480⟩,⟨Z1184,(R Z5050 u127 127),Z1184,Z1184⟩,⟨Z1943,(R Z5624 u127 127),Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z6765,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z572,(R Z4175 u120 120),Z7490,Z572⟩,⟨Z1358,(R Z5193 u84 84),Z1358,Z1358⟩,⟨Z2154,(R (R Z5761 u100 100) u103 103),Z2154,Z2154⟩,⟨Z2859,Z6856,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3392,Z7088,(R u1 Z102 1)⟩,⟨(R u8 Z792 8),(R Z4555 u100 100),Z7688,(R u8 Z792 8)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5362 u84 84) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2300 45),Z6146,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z320,Z3591,Z7267,Z320⟩,⟨Z1095,(R (R Z4948 u84 84) u120 120),Z7846,Z1095⟩,⟨(R Z1762 u100 100),(R Z5520 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2506 113),Z6554,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z504,Z3861,(R Z7421 u80 80),Z504⟩,⟨(R u8 Z1209 8),(R (R Z5084 u84 84) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1967,Z5657,Z1967,Z1967⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z6786 u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z590,Z4231,Z7514,Z590⟩,⟨Z1391,(R Z5231 u120 120),Z1391,Z1391⟩,⟨Z2180,Z5797,Z2180,Z2180⟩,⟨(R u60 Z3005 60),Z6881,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3436,Z7119,(R u8 Z148 8)⟩,⟨Z926,(R (R Z4635 u103 103) u120 120),Z7725,Z926⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6298 u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u8 Z361 8),Z3649,(R Z7303 u80 80),(R u8 Z361 8)⟩,⟨Z1125,(R Z4981 u100 100),Z1125,Z1125⟩,⟨(R Z1817 u103 103),(R Z5560 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),Z6715,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z533,Z4066,(R Z7441 u80 80),Z533⟩,⟨(R u29 Z1255 29),(R Z5123 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,(R (R Z5686 u103 103) u127 127),Z2001,Z2001⟩,⟨Z2779,Z6809,Z2779,Z2779⟩⟩,⟨⟨(R Z616 u80 80),Z4314,Z7559,(R Z616 u80 80)⟩,⟨Z1413,Z5261,Z1413,Z1413⟩,⟨Z2212,(R Z5842 u127 127),Z2212,Z2212⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6942 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32460 ok32460)
