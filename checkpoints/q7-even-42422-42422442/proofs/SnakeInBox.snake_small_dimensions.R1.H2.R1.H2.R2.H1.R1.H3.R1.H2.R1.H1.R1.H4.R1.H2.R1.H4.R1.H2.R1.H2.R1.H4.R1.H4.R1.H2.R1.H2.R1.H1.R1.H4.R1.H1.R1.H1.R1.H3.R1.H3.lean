import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s39141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 8560226073697495678984) (lf 57349)) (node (lf 999886538786652302) (lf 1144024264971190339) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 40136939708425) (lf 95662612267048) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1130500273023090702) (lf 15906676933) (lf 15906676933))) (node (node (lf 13355835527) (lf 3342701) (lf 134150351650836) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 702640709391581200) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395977) (lf 9298167914032467279916) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735087) (lf 16845684774) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154255887) (lf 123156241842200) (lf 108863462883376) (lf 3154255887)) (node (lf 97318457409680) (lf 95662612267032) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553853078) (lf 139646433067072) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007273) (lf 1130538757541249062) (lf 2007273) (lf 2007273))) (node (node (lf 46732801155093) (lf 783720897659125804) (lf 1107975676206186532) (lf 46732801155093)) (node (lf 12684992669) (lf 10469605404) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 1130493675550572552) (lf 1040479) (lf 1040479)) (node (lf 3293449) (lf 138004682096728) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138823) (lf 3457357) (lf 114358605185036) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 963886881576763476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57730333745161) (lf 524328) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 1107970730014720014) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 108861718052886) (lf 79791760605869319544422404)) (node (lf 103915460010125) (lf 9371657637358869921808) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 954858784151928878) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 16846258284) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206178758790) (lf 89620667269148) (lf 140750642741316) (lf 783713206178758790)) (node (lf 1466519) (lf 138546787221528) (lf 1466519) (lf 1466519)) (node (lf 778333) (lf 116561655005256) (lf 778333) (lf 778333)) (node (lf 114852565098911132447113276) (lf 1107982275759226928) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 17044108140551) (lf 954870335063883822) (lf 8707908129171172032550) (lf 17044108140551)) (node (lf 17114325151) (lf 86865713889310) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450662480) (lf 1071941932593037320) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3408153) (lf 1071986464089030764) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 81373390077966) (lf 2483134469)) (node (lf 11745419399) (lf 1135024764781297750) (lf 11745419399) (lf 11745419399)) (node (lf 1044949476249731208) (lf 17046683688) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353597059530792) (lf 85222083985428) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 13624270987) (lf 3178881) (lf 7674737329858134196246) (lf 13624270987)) (node (lf 131403519221931) (lf 900799095143563280) (lf 131403519221931) (lf 131403519221931)) (node (lf 102762974708232082422267924) (lf 116553870213172) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549845) (lf 891802896575283236) (lf 16980549845) (lf 16980549845))) (node (node (lf 79724190736521) (lf 86865915314206) (lf 15838576728) (lf 79724190736521)) (node (lf 1007677) (lf 711654508132024348) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 1135024762163740748) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106302) (lf 1098986071620747332) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48929945329673) (lf 117653515960355) (lf 9445840948013237714992) (lf 48929945329673)) (node (lf 46734412161093) (lf 86865713987614) (lf 46734412161093) (lf 46734412161093)) (node (lf 942147) (lf 1130493675819008012) (lf 942147) (lf 942147)) (node (lf 3178789) (lf 91268592222216) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 7674638246268285353998) (lf 1006706695)) (node (lf 7181017131) (lf 17046683715) (lf 7181017131) (lf 7181017131)) (node (lf 5436399631) (lf 11543248940) (lf 5436399631) (lf 5436399631)) (node (lf 68726792429645) (lf 1130511268676403222) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95118293049483) (lf 89620801110040) (lf 127554355527716) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 139647641436176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 14227767348) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783975) (lf 882796796832153638) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 1144001175226966046) (lf 140753461313646) (lf 1543675923)) (node (lf 1466523) (lf 9371720694350722990108) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 85221681618958) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 1107994370387132486) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020038606868) (lf 117653516083264) (lf 1062958370959065158) (lf 10478164998020038606868)) (node (lf 5839069255) (lf 116558836432926) (lf 5839069255) (lf 5839069255)) (node (lf 8929278100447367282850) (lf 1071941932861472780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 7674593206973476683784) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 1071931485487562760) (lf 155655)) (node (lf 1335331) (lf 117660831105100) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 11677319208) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 1130512367651176462) (lf 15369543845) (lf 15369543845))) (node (node (lf 7305658333200028598407) (lf 3539315) (lf 882786896731209748) (lf 7305658333200028598407)) (node (lf 90673421238059478307602444) (lf 702640711807500304) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396644407632368042000) (lf 95662612316206) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139654017663206) (lf 16845930564) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 87420906365067) (lf 1597464) (lf 129754184122416) (lf 87420906365067)) (node (lf 3557187603) (lf 4295393304) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603545) (lf 1144030862041055296) (lf 48934106603545) (lf 48934106603545)) (node (lf 1040507) (lf 1130512369932877872) (lf 1040507) (lf 1040507))) (node (node (lf 83418980840614172431630340) (lf 94568939356204) (lf 9445795905419894161444) (lf 83418980840614172431630340)) (node (lf 1564735) (lf 8265096193911231774748) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1130500272620437512) (lf 17114603743) (lf 17114603743)) (node (lf 3244301) (lf 138005219033176) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3457359) (lf 130851279847436) (lf 1204363)) (node (lf 125905692565637) (lf 14228676692) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 954873077803057192) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 1130485979774369812) (lf 16577847527) (lf 16577847527))) (node (node (lf 110510650499205) (lf 3391869) (lf 129752439291926) (lf 110510650499205)) (node (lf 8707709976289488486564) (lf 79169132494864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8929188018558074372242) (lf 1144009971320061998) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329415221) (lf 16846274670) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44531361898509) (lf 963877533110681628) (lf 129755660517446) (lf 44531361898509)) (node (lf 2023615) (lf 1008923970718318616) (lf 2023615) (lf 2023615)) (node (lf 778315) (lf 9298122893429356281928) (lf 778315) (lf 778315)) (node (lf 9445872513900345000124) (lf 1130512371275055172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10256777027746147745798) (lf 11677491246) (lf 882802289893998640) (lf 10256777027746147745798)) (node (lf 11806492703664705601584) (lf 1134993975837786142) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1153045214564942032) (lf 1107970729612066824) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375389) (lf 1108016360619688046) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 96766553096206) (lf 4630814725)) (node (lf 22542605918217) (lf 1144031966183538774) (lf 22542605918217) (lf 22542605918217)) (node (lf 128656485138570) (lf 8264925065921484406828) (lf 128656485138570) (lf 128656485138570)) (node (lf 128108541542600) (lf 1071941933398343700) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 24740957888523) (lf 89619861536784) (lf 9076734915458884042774) (lf 24740957888523)) (node (lf 105015240155279) (lf 1143993478645448720) (lf 105015240155279) (lf 105015240155279)) (node (lf 134705007206597) (lf 138546787123252) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 1044925283906158628) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 954852741804097566) (lf 17180917848) (lf 114908697059465)) (node (lf 1007679) (lf 85765396955164) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 8265105231896812109908) (lf 1663131) (lf 1663131)) (node (lf 2105473) (lf 1153059506470518852) (lf 2105473) (lf 2105473))) (node (node (lf 1261056275853246472) (lf 426019) (lf 936856480538820676) (lf 1261056275853246472)) (node (lf 97926090784102505085681668) (lf 1144001175226843166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 1130500272888872972) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 114358336749576) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3260771) (lf 82473304375316) (lf 1543626759)) (node (lf 11745452171) (lf 1144052856904466556) (lf 11745452171) (lf 11745452171)) (node (lf 7449665551) (lf 7896107278036934131756) (lf 7449665551) (lf 7449665551)) (node (lf 13429788191944845590604) (lf 137998776336406) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 95118293049477) (lf 10939170840) (lf 140748495257636) (lf 95118293049477)) (node (lf 35737416622121) (lf 86864908501016) (lf 35737416622121) (lf 35737416622121)) (node (lf 47834326425623) (lf 1144031961552699444) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023655) (lf 936839992360697894) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 95668450738216) (lf 747687704002871332) (lf 14161191059)) (node (lf 2056347) (lf 963856087936040988) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 114359612170320) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 114359611883600) (lf 3285391) (lf 3285391))) (node (node (lf 846763051944411276) (lf 548928) (lf 9076843028238220197958) (lf 846763051944411276)) (node (lf 127008023060679) (lf 138549069316126) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 1107970729880502284) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 7674638242969750470664) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3293509) (lf 78074720927756) (lf 286731)) (node (lf 417827) (lf 622659) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 116553870114856) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1044920335231418382) (lf 7047274567) (lf 7047274567))) (node (node (lf 40133315338247) (lf 3309941) (lf 8781541973183208931348) (lf 40133315338247)) (node (lf 130303739125925) (lf 9371648630159615164432) (lf 130303739125925) (lf 130303739125925)) (node (lf 15034097808) (lf 1135002771930906670) (lf 15034097808) (lf 15034097808)) (node (lf 139654017630382) (lf 16846028880) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 96217938927759) (lf 89620666974236) (lf 108864805060676) (lf 96217938927759)) (node (lf 1990835) (lf 116553870213144) (lf 1990835) (lf 1990835)) (node (lf 53332287332377) (lf 1144031961552699456) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089211) (lf 1044931880975925296) (lf 2089211) (lf 2089211))) (node (node (lf 954848892909928580) (lf 1008900885470511148) (lf 9445525690541763067942) (lf 954848892909928580)) (node (lf 4228243487) (lf 9298122869240100470812) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1130512367248523272) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 1062977065811017832) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3391829) (lf 738667310608580620) (lf 1597587)) (node (lf 125355399856260) (lf 1144030864524427348) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455598217) (lf 116553870311464) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 747682760227078164) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960357789828) (lf 3506557) (lf 6493992586751244533782) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 963849490866176016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327135158293) (lf 9298122879135705120814) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 16510050422) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 26939175837705) (lf 13087506460) (lf 140750776959046) (lf 26939175837705)) (node (lf 12013854871) (lf 15033171992) (lf 12013854871) (lf 12013854871)) (node (lf 1810643) (lf 139651399532616) (lf 1810643) (lf 1810643)) (node (lf 70927023792239) (lf 107762542116932) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10671546503) (lf 1144009973803499566) (lf 9445624775231123537968) (lf 10671546503)) (node (lf 581699) (lf 94568603549726) (lf 581699) (lf 581699)) (node (lf 140752589668560) (lf 698136016963354636) (lf 140752589668560) (lf 140752589668560)) (node (lf 3490077) (lf 6051162634893771505672) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 9530179598) (lf 13221568645)) (node (lf 57727112241161) (lf 1135030262339436640) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 94563100688428) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 10403102742) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217707533) (lf 107212047908880) (lf 9445795897723312766998) (lf 42334217707533)) (node (lf 131403384971431) (lf 109960827043856) (lf 131403384971431) (lf 131403384971431)) (node (lf 990909030104334484) (lf 1008916274136809524) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1684415537856004198) (lf 1130534359360454692) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 114910844559501) (lf 1008895937332641822) (lf 135255500439656) (lf 114910844559501)) (node (lf 1548467) (lf 954848888546983964) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 139652204838996) (lf 6510321741) (lf 6510321741)) (node (lf 70926889394241) (lf 1044943975603830854) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 221195) (lf 138549404860468) (lf 1071964470836396100) (lf 221195)) (node (lf 125908377215173) (lf 1134993975837982750) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1130512367516958732) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 130851011411976) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 96766955749396) (lf 4764917767)) (node (lf 24741897609229) (lf 79168327057424) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879407054862) (lf 1008900880974053420) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 138554371817700) (lf 1071941933532561430) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 774704907479523466) (lf 109962102112280) (lf 114360350015526) (lf 774704907479523466)) (node (lf 26941055115281) (lf 3489988632) (lf 26941055115281) (lf 26941055115281)) (node (lf 103366625961301253300994070) (lf 16912449588) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783959) (lf 1130531060959739942) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 10939367464) (lf 8560081973902582349860) (lf 1220629)) (node (lf 4362575917) (lf 954848888547180572) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 698136016694919176) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 1130533262801600592) (lf 3449251) (lf 3449251))) (node (node (lf 8117414155484147122316) (lf 139646432993344) (lf 1107999865461997648) (lf 8117414155484147122316)) (node (lf 963880284776317062) (lf 900814488306286632) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 1130485979371716622) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 882780299661443080) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 91268860657676) (lf 1138821)) (node (lf 1466531) (lf 139648916504652) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 5100797992) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1071941932995690510) (lf 7449927719) (lf 7449927719))) (node (node (lf 40134926082057) (lf 3252619) (lf 90170020102166) (lf 40134926082057)) (node (lf 130304007577765) (lf 711647911062257680) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 11677466670) (lf 5839167571) (lf 5839167571)) (node (lf 7986896979) (lf 2056280) (lf 7986896979) (lf 7986896979))) (node (node (lf 711647915559436422) (lf 89620667072540) (lf 129755526299716) (lf 711647915559436422)) (node (lf 11363716799950764785700) (lf 13422362648) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103971162662587912732344344) (lf 17046683712) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 70926889558125) (lf 1071953478740197424) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 116558702747780) (lf 13087637548) (lf 8781587019075087368230) (lf 116558702747780)) (node (lf 1564831) (lf 139648446742556) (lf 1564831) (lf 1564831)) (node (lf 106390194929471084095537232) (lf 1044920334828765192) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3277077) (lf 1130537662458789992) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 891789697939456012) (lf 1409359877)) (node (lf 10847144907794660253730) (lf 14362001443) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 936859236700815496) (lf 14362001448) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621353597059760200) (lf 891797948303196180) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5033271307) (lf 3408255) (lf 747680007421476886) (lf 5033271307)) (node (lf 61026184060943) (lf 94567664025616) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 138550143057966) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 747687708499165220) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389073414974177288) (lf 89620801191966) (lf 130855843250256) (lf 10035389073414974177288)) (node (lf 516157) (lf 711654505716105244) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1135023662652096588) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 1062957274601717828) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963857191810515078) (lf 109955995164724) (lf 1071953475720118320) (lf 963857191810515078)) (node (lf 1630403) (lf 7895990176750040891422) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 698140415009931276) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 82472499068936) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 135249460641806) (lf 11074183301)) (node (lf 57727649128457) (lf 16912449603) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344237589254090412032012) (lf 1135001672419278892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1130494776001740822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000833945388945089052676) (lf 10939924496) (lf 107763145932836) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 116557896908816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653250196) (lf 123151745384500) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086116386390102) (lf 1130538757407031332) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7674638247921714299016) (lf 1134996726899245086) (lf 135255768875116) (lf 7674638247921714299016)) (node (lf 1564843) (lf 774704901304713244) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 138553498501216) (lf 8389369941) (lf 8389369941)) (node (lf 17249067233) (lf 1071965573368102982) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269899) (lf 5100822592) (lf 8560226107782356140102) (lf 1269899)) (node (lf 1026930679425286276) (lf 963857187447865374) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 1044920335097200652) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 6493992579054663139336) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 9932832788) (lf 11208302727)) (node (lf 59926672416781) (lf 9663873040) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 116559775957036) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413930598572) (lf 1130538756467507222) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973579) (lf 116553870237720) (lf 130853024677926) (lf 1140973579)) (node (lf 11215908654132681342992) (lf 954857684640038936) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568553951430) (lf 117653516156992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105591) (lf 1130534359494672422) (lf 2105591) (lf 2105591))) (node (node (lf 15944596496389) (lf 1335336) (lf 8781541981979301953572) (lf 15944596496389)) (node (lf 8389107765) (lf 109961632350236) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 698140414741495816) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 127553751547992) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777399822) (lf 109964249628744) (lf 1153049056546455640) (lf 10551960982613777399822)) (node (lf 1646665) (lf 11543085096) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1130493675953225742) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 8560181037701221892104) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 8707800026287440527368) (lf 286725)) (node (lf 999903581552459926) (lf 116559171977292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852103) (lf 954858784151683112) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 882790748645785614) (lf 15906676901) (lf 15906676901))) (node (node (lf 11208417415) (lf 3244399) (lf 135249863294996) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 6346382602065745772560) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388905489) (lf 9371954890327439704108) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584176538450182190) (lf 11812429872) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 2080497675) (lf 286744) (lf 114361021104176) (lf 2080497675)) (node (lf 11879694480) (lf 954858784151683096) (lf 11879694480) (lf 11879694480)) (node (lf 9076798001593970114710) (lf 963886874261880896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105577) (lf 882802294390292528) (lf 2105577) (lf 2105577))) (node (node (lf 29139004465157) (lf 878297596391964716) (lf 1153011673150980132) (lf 29139004465157)) (node (lf 16980091053) (lf 1134992876326453276) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 747682759421771784) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 134150821412952) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3490125) (lf 9395961868) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1008922875703066708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 138546787123240) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1130538755930636302) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 114359276273686) (lf 79791760605869320014209030)) (node (lf 130304812884133) (lf 774698303698042896) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309199059) (lf 963865983540887598) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 15972810779) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 107212853313564) (lf 114362497499206) (lf 1187857)) (node (lf 2023603) (lf 963886874261880856) (lf 2023603) (lf 2023603)) (node (lf 761939) (lf 9298113886230101524552) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 1130538758212337712) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 47830836387863) (lf 963865988708352046) (lf 9445777892120896274470) (lf 47830836387863)) (node (lf 1441187619047702576) (lf 900806791724859422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12987084341976316444752) (lf 1130534357481406472) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3424537) (lf 1130534364192292972) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 82472901722126) (lf 4630618117)) (node (lf 15503581351) (lf 1135024766928781398) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1144052852273938472) (lf 1663051) (lf 1663051)) (node (lf 1621353596925313064) (lf 137998642118676) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 13624500363) (lf 10939293748) (lf 8560181045397803286550) (lf 13624500363)) (node (lf 105015240155303) (lf 79169937899536) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974726248130400518164) (lf 117653516058676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443547861) (lf 1130512369127571492) (lf 16443547861) (lf 16443547861))) (node (node (lf 97316511015053) (lf 86865915412510) (lf 15972810840) (lf 97316511015053)) (node (lf 516147) (lf 7895918118056491204636) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 15033172044) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 1130537660042870852) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1261021641035644936) (lf 117658683621428) (lf 891820484265033796) (lf 1261021641035644936)) (node (lf 55531042086981) (lf 86866519293982) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 747682759690207244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 96766150443016) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 882783598196326414) (lf 1543577607)) (node (lf 11745468587) (lf 17047249022) (lf 11745468587) (lf 11745468587)) (node (lf 7449747471) (lf 1135001672419377196) (lf 7449747471) (lf 7449747471)) (node (lf 68726792429613) (lf 891797948437413910) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 86321394720901) (lf 86865915133976) (lf 129753378816036) (lf 86321394720901)) (node (lf 1450033) (lf 85766202163224) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1008923970718318644) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 1130511269750145062) (lf 17114783959) (lf 17114783959))) (node (node (lf 3422724115) (lf 1144021518340046878) (lf 135256305746036) (lf 3422724115)) (node (lf 2056371) (lf 95667980976156) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 90170356359204) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 1130538759688732742) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020038606860) (lf 123156241842240) (lf 1071965570348023878) (lf 10478164998020038606860)) (node (lf 6912925767) (lf 117658348077086) (lf 6912925767) (lf 6912925767)) (node (lf 7315726437) (lf 1130534357749841932) (lf 7315726437) (lf 7315726437)) (node (lf 3506479) (lf 747672310840082440) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 8707908112678497615880) (lf 286727)) (node (lf 303139) (lf 123151745384515) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 4295393320) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 936833944174329870) (lf 1892455) (lf 1892455))) (node (node (lf 1122313) (lf 3195253) (lf 8560172037099036901396) (lf 1122313)) (node (lf 97318390292645) (lf 7822122127965194256400) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 963865983540690990) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144045712696983726) (lf 13288824902) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96216999387275) (lf 138549404860440) (lf 130853695766576) (lf 96216999387275)) (node (lf 7717953587) (lf 426008) (lf 7717953587) (lf 7717953587)) (node (lf 53332287348761) (lf 1008923970718318656) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007731) (lf 936845489918836784) (lf 1007731) (lf 1007731))) (node (node (lf 117108525670547) (lf 107213927055404) (lf 9445831934216913190948) (lf 117108525670547)) (node (lf 4362592303) (lf 116558702215196) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 882790748243132424) (lf 15101321375) (lf 15101321375)) (node (lf 3293453) (lf 140747891277912) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3539279) (lf 135249326424076) (lf 1335435)) (node (lf 94569074278532) (lf 1135023665269669972) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614601) (lf 963880277192015912) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 10403086356) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174032212100) (lf 3416479) (lf 130851950936086) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 900799095143464976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 7896161322331974303790) (lf 1744981) (lf 1744981)) (node (lf 64329148440629) (lf 16375832692) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 26939175854089) (lf 1008892084880957468) (lf 130855172161606) (lf 26939175854089)) (node (lf 1368215) (lf 14362001432) (lf 1368215) (lf 1368215)) (node (lf 680011) (lf 123158724870216) (lf 680011) (lf 680011)) (node (lf 9445872513899808129212) (lf 936856485035114564) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671546515) (lf 13087653934) (lf 9445615768031868780592) (lf 10671546515)) (node (lf 1441222253865320496) (lf 774706000816341022) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 123709958095056) (lf 1130538755527983112) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391773) (lf 1130538762373087342) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 107761669537806) (lf 9463472261)) (node (lf 57727112241189) (lf 15033720928) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 95669054717996) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1130534358286712852) (lf 1925227) (lf 1925227))) (node (node (lf 42333143932939) (lf 774698305241579536) (lf 9445669796933746163734) (lf 42333143932939)) (node (lf 131404458762415) (lf 79169937997840) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330671253) (lf 139646432968756) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975260759) (lf 1062939682415673380) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 114910844559503) (lf 954849988058832926) (lf 129757942218856) (lf 114910844559503)) (node (lf 417835) (lf 85766202261532) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 117661971955796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023841377) (lf 936857584546742342) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1269787) (lf 1335348) (lf 8560226106682844512324) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 954849988058808350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 882790748511567884) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 9127526408) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 7674521155976508391444) (lf 2617368583)) (node (lf 15772016811) (lf 702640708586242064) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879407054918) (lf 109962706092076) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13429720636300764741676) (lf 1044920335768289302) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6346382602072256233604) (lf 10939269144) (lf 96768163708966) (lf 6346382602072256233604)) (node (lf 26941189333009) (lf 86865713807384) (lf 26941189333009) (lf 26941189333009)) (node (lf 65426781003799) (lf 15033172020) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023639) (lf 91269867700262) (lf 2023639) (lf 2023639))) (node (node (lf 12013723795) (lf 107214061027368) (lf 8707610890496253411364) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 10469408796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 130852286586990) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 138002668650576) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 1597504) (lf 9076897071433748742214) (lf 990878240020267148)) (node (lf 118210990497927) (lf 139648580960286) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 1130538755796418572) (lf 7852630117) (lf 7852630117)) (node (lf 3309873) (lf 8560081958509419560968) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 81373255860236) (lf 548883)) (node (lf 1351843) (lf 1597516) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 117653515960360) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1130531059349127182) (lf 7047274535) (lf 7047274535))) (node (node (lf 13745036271621) (lf 3162487) (lf 936830092259754004) (lf 13745036271621)) (node (lf 130303739125901) (lf 711647908646338576) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329702032) (lf 1144009971319865390) (lf 123159329702032) (lf 123159329702032)) (node (lf 1144045712696983726) (lf 720923) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911371) (lf 774708756574732316) (lf 114362363281476) (lf 96217938911371)) (node (lf 64324987412517) (lf 117653516058648) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972287513) (lf 15033172032) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056435) (lf 1130531061630828592) (lf 2056435) (lf 2056435))) (node (node (lf 116558702747794) (lf 11543085091) (lf 882796792335859750) (lf 116558702747794)) (node (lf 8523341871) (lf 9371909845535072895004) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621446814) (lf 936833943771676680) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3490065) (lf 1130533264412213352) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 8560027917512914272268) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1144030862041055299) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 117653516156968) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 792718756500865044) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960827576454) (lf 3539325) (lf 7305649325995941199894) (lf 109960827576454)) (node (lf 1433647) (lf 9664004112) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 9371909855430677545006) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798452) (lf 16846340214) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 44531361882121) (lf 1134996726765027356) (lf 13959364688) (lf 44531361882121)) (node (lf 12819161239) (lf 16912449560) (lf 12819161239) (lf 12819161239)) (node (lf 1810635) (lf 963886874261880908) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634616894) (lf 138001863344196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 118208171532423) (lf 10939269172) (lf 936845485422542896) (lf 118208171532423)) (node (lf 614467) (lf 9297933719155262193694) (lf 614467) (lf 614467)) (node (lf 140752589652176) (lf 1130481581190922252) (lf 140752589652176) (lf 140752589652176)) (node (lf 3522845) (lf 78074452492296) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 127552879132686) (lf 10000375941)) (node (lf 26940786647049) (lf 1135030259721961539) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 954857684640104492) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 16845553686) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143932933) (lf 107212048007184) (lf 9076897045045469675542) (lf 42333143932933)) (node (lf 131404458746023) (lf 954842291477512208) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098999269653364884) (lf 13422362676) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1684415537856004182) (lf 1098968479434702884) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 114910844559497) (lf 10940039198) (lf 140753058660456) (lf 114910844559497)) (node (lf 1548459) (lf 963856087935942684) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 123159664394326) (lf 8389402717) (lf 8389402717)) (node (lf 1729453183866994784) (lf 1130531063107223622) (lf 1729453183866994784) (lf 1729453183866994784))) (node (node (lf 1286299) (lf 138551552344116) (lf 1107993268392230980) (lf 1286299)) (node (lf 117111478853765) (lf 900806791993557022) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 936833944040112140) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 134149546344456) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 107762072190996) (lf 4765048839)) (node (lf 59926403964965) (lf 900799095143333904) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879407022094) (lf 11543347244) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1135037413930598572) (lf 1130534358420930582) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 774704907278172292) (lf 10939367448) (lf 11140792358) (lf 774704907278172292)) (node (lf 35737416605713) (lf 109955994943512) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038939215052822) (lf 17046683700) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896681) (lf 1062940781927301158) (lf 16577896681) (lf 16577896681))) (node (node (lf 15944596496403) (lf 13086851112) (lf 9076590807967389319204) (lf 15944596496403)) (node (lf 4362575901) (lf 10469507100) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 1130481580922486792) (lf 6510338135) (lf 6510338135)) (node (lf 3482023) (lf 1071971070926241872) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 139651063988288) (lf 1153035862406791248) (lf 1302559)) (node (lf 1035937878814244998) (lf 94563100622888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 10403037198) (lf 7852564517) (lf 7852564517)) (node (lf 3522869) (lf 8560172030501967134728) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 96766418878476) (lf 1204357)) (node (lf 1351717) (lf 139651063988300) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 116553870213160) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 1130534357884059662) (lf 7986798663) (lf 7986798663))) (node (node (lf 79790579942186610048679940) (lf 3277175) (lf 91269531746326) (lf 79790579942186610048679940)) (node (lf 103915728511117) (lf 7822131135164449013776) (lf 103915728511117) (lf 103915728511117)) (node (lf 7718215763) (lf 1144009971319963694) (lf 7718215763) (lf 7718215763)) (node (lf 111830139851395719213236274) (lf 15570526312) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 783705509597364358) (lf 85766403784732) (lf 130855037943876) (lf 783705509597364358)) (node (lf 11363716799950764785684) (lf 116553870311448) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12691760790363645214744) (lf 1144052852273938496) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 114852675792889672658419772) (lf 1130534360165761072) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 1144021519279570988) (lf 1044926379995103270) (lf 1237015)) (node (lf 2089151) (lf 774706000279437342) (lf 2089151) (lf 2089151)) (node (lf 12986944728738600517712) (lf 1130531058946473992) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162391) (lf 1108013062084804712) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 8781541968785162420236) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 14362632278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560226109437932765320) (lf 1135024762163740712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621353597059760168) (lf 1130512368053829652) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 80396297311661228071944203) (lf 3473791) (lf 9002758787979561713686) (lf 80396297311661228071944203)) (node (lf 61026049777679) (lf 9371720687753653223440) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 139649654702126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662549) (lf 1130494776941264932) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389090457605750796) (lf 774708756708950046) (lf 135253889826896) (lf 10035389090457605750796)) (node (lf 499763) (lf 6346391615862070296604) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 1144030862041055308) (lf 1827019) (lf 1827019)) (node (lf 141304358887647) (lf 1130533261996294212) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 13745439023113) (lf 10939367476) (lf 1153018270220746800) (lf 13745439023113)) (node (lf 1663171) (lf 8264925058224903012382) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 10403020812) (lf 843843) (lf 843843)) (node (lf 3473695) (lf 6124994647185017716744) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 140747018862606) (lf 13221666949)) (node (lf 10920688686960707141640) (lf 16913031292) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 100344827939109294114947084) (lf 1144008871808237612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 792718756635082774) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 9664225296) (lf 108862657576996) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 117657408552976) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 622644) (lf 1761367) (lf 1761367)) (node (lf 17114783987) (lf 1153011674963247140) (lf 17114783987) (lf 17114783987))) (node (node (lf 936845489248256140) (lf 1134993975838007326) (lf 140753327095916) (lf 936845489248256140)) (node (lf 1564827) (lf 774704902915325980) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 139653010145376) (lf 6241820701) (lf 6241820701)) (node (lf 17249050849) (lf 1130534361642156102) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 116559171977280) (lf 9076734941847163109446) (lf 1286173)) (node (lf 8412670170696942895236) (lf 10603823134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 1130531059214909452) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 738665111585325064) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 127553281785876) (lf 13355786375)) (node (lf 33538124849165) (lf 1134986279256260624) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510223437) (lf 117659287601196) (lf 6510223437) (lf 6510223437)) (node (lf 138554371768492) (lf 11007123492) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1140973575) (lf 116561319460888) (lf 135251071254566) (lf 1140973575)) (node (lf 97318524526737) (lf 963864884028997656) (lf 97318524526737) (lf 97318524526737)) (node (lf 999917328870719638) (lf 123151745384512) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023657) (lf 1098969578946330662) (lf 2023657) (lf 2023657))) (node (node (lf 29139004497941) (lf 548904) (lf 9076689887159191650340) (lf 29139004497941)) (node (lf 4094009373) (lf 9298059818845317169180) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 10402988040) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 138004279394392) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572064459407374) (lf 963880282359513160) (lf 1071986461069115480) (lf 86441664369572064459407374)) (node (lf 44535120453701) (lf 95661001654312) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 747682759824424974) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 8707754990291166740488) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 1044909887320686600) (lf 548869)) (node (lf 999903581552459918) (lf 116553870311491) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874311) (lf 963865983540641832) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 1130511268139532302) (lf 16443547845) (lf 16443547845))) (node (node (lf 13355901063) (lf 3285391) (lf 9445525680646158417940) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 702640710196887568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395921) (lf 138550008840236) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485231) (lf 16845766704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3154370575) (lf 1335320) (lf 11811881008) (lf 3154370575)) (node (lf 11879678096) (lf 11677319192) (lf 11879678096) (lf 11879678096)) (node (lf 53332287348821) (lf 1008922871206674496) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753999134952) (lf 1130511270421233712) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 46732801187861) (lf 94568939257900) (lf 8707908128071660404772) (lf 46732801187861)) (node (lf 16980091037) (lf 1144000075715411996) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 1130494775062216712) (lf 8523603999) (lf 8523603999)) (node (lf 3391755) (lf 138005084799064) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1335431) (lf 3359055) (lf 127552744914956) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 14228414548) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147973) (lf 139646432968744) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1153006726288506894) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605869320014209028) (lf 3219847) (lf 10067050518) (lf 79791760605869320014209028)) (node (lf 130303739076749) (lf 783705503087001616) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 11677564974) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 15973179502) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 954852741669879836) (lf 13288276038) (lf 9346855575561)) (node (lf 1564839) (lf 14227767320) (lf 1564839) (lf 1564839)) (node (lf 761931) (lf 8265105225299742343240) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 1153018272033013808) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 47830433718279) (lf 1008901984982138926) (lf 9445795906519405789222) (lf 47830433718279)) (node (lf 11806492703664705601584) (lf 963857187447570462) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 141302345490641) (lf 1098963530357309448) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490073) (lf 1130537662727225452) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 90169483231246) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1144031964036055126) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 630859) (lf 7379481350381815316524) (lf 630859) (lf 630859)) (node (lf 15638257865) (lf 1044920335634071572) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 1597475) (lf 9002902903167637831702) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 954842291477315600) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704470319301) (lf 123151745286196) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 90170356072484) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114908697059469) (lf 86866519416862) (lf 16375513176) (lf 114908697059469)) (node (lf 516139) (lf 86871887822876) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 16912449612) (lf 1728667) (lf 1728667)) (node (lf 9445881521099197104318) (lf 1107993270875504708) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1261056275853262868) (lf 123156241842228) (lf 8781541999571487998020) (lf 1261056275853262868)) (node (lf 46734412128261) (lf 1008893184392462366) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 1130494775330652172) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 107761266884616) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 891790797451083790) (lf 2617319431)) (node (lf 11611234443) (lf 1144052854756982908) (lf 11611234443) (lf 11611234443)) (node (lf 7449698375) (lf 1144008871808335916) (lf 7449698375) (lf 7449698375)) (node (lf 59930162339885) (lf 936833944711200790) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 95117487743109) (lf 94568939094040) (lf 130852890460196) (lf 95117487743109)) (node (lf 35737416622125) (lf 85767007469592) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254295) (lf 14362001460) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089207) (lf 891803996086911014) (lf 2089207) (lf 2089207))) (node (node (lf 10134659219) (lf 94568939094056) (lf 140753998184566) (lf 10134659219)) (node (lf 1400987) (lf 9371729701549977747484) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 96767426125872) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 1153030366660919366) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663780156267462668) (lf 524323) (lf 1098987168514900038) (lf 85837127663780156267462668)) (node (lf 5839052807) (lf 9371909846634584522782) (lf 5839052807) (lf 5839052807)) (node (lf 7852597349) (lf 1098963530625744908) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 8707610875103090622472) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 9445795890026731372552) (lf 548871)) (node (lf 319523) (lf 622627) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 109955995041832) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 85221681332238) (lf 7449944167) (lf 7449944167))) (node (node (lf 13745036271623) (lf 3228021) (lf 891794095985967124) (lf 13745036271623)) (node (lf 97318390292621) (lf 85771570872336) (lf 97318390292621) (lf 97318390292621)) (node (lf 15034097864) (lf 1008901980485484590) (lf 15034097864) (lf 15034097864)) (node (lf 131407344877742) (lf 16845946950) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87420906365063) (lf 139648916504600) (lf 135251742343216) (lf 87420906365063)) (node (lf 7717937171) (lf 138546787024920) (lf 7717937171) (lf 7717937171)) (node (lf 48934106505241) (lf 14362001472) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007723) (lf 96767425839152) (lf 1007723) (lf 1007723))) (node (node (lf 117108525670533) (lf 954857689941966892) (lf 7674638259462424887334) (lf 117108525670533)) (node (lf 4362592287) (lf 8265105201110486532124) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 1130511267736879112) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 140746079297624) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3244369) (lf 140746884644876) (lf 1597579)) (node (lf 125355869642914) (lf 1135023662652096579) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595147913) (lf 13422362664) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 16845537300) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3441021) (lf 135249997512726) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 79169937801232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972369477) (lf 116559910174766) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329300533) (lf 16375570548) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 44531361898505) (lf 10940022812) (lf 134153707094086) (lf 44531361898505)) (node (lf 2023591) (lf 1135024762163740696) (lf 2023591) (lf 2023591)) (node (lf 104576584825608356753915930) (lf 9298167929425630068808) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 1130517868833275972) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171532435) (lf 1135002774548742190) (lf 891809489148756016) (lf 118208171532435)) (node (lf 1441222253865304112) (lf 774706002426953758) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 140752589668572) (lf 1153006725885853704) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440925) (lf 1153059509691744372) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 108861181181966) (lf 10000343173)) (node (lf 26940786663433) (lf 15033172035) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 9371729710346070769708) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 1130537656821645332) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957921293) (lf 107212047810576) (lf 1098960780235833366) (lf 24740957921293)) (node (lf 131403519221903) (lf 9664200720) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704470204565) (lf 109956263641140) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975162455) (lf 1130533259848810532) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 97316510998665) (lf 963859941058854942) (lf 130857453863016) (lf 97316510998665)) (node (lf 94905178124558540946620442) (lf 900805692213231644) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 123159530176596) (lf 1810525) (lf 1810525)) (node (lf 70927023841345) (lf 108862053744710) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 237595) (lf 548916) (lf 1044942872669519940) (lf 237595)) (node (lf 97926681115941660810297348) (lf 963857187447767070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1130511268005314572) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 127552476479496) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 90169885884436) (lf 4764852231)) (node (lf 15771984011) (lf 711647907975200784) (lf 15771984011) (lf 15771984011)) (node (lf 12322848423588385046542) (lf 954857684640301100) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104127639725) (lf 1130531059885998102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 702640716170477700) (lf 4496818200) (lf 107763280150566) (lf 702640716170477700)) (node (lf 35737416622097) (lf 86866519113752) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426780905495) (lf 1135030259721961524) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 137999850078246) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14161207443) (lf 10939269160) (lf 9445480653445977653284) (lf 14161207443)) (node (lf 1548349) (lf 1144000075715215388) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 698134917183275016) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 1044949473161969744) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873428) (lf 138546787147840) (lf 1044949469739286608) (lf 990895282651873428)) (node (lf 127007083520135) (lf 9372080983420424912926) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693637) (lf 698139315632504846) (lf 7315693637) (lf 7315693637)) (node (lf 3326257) (lf 9445525674049088651272) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 82472767504396) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 138546787221571) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 426024) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 1062934733740933134) (lf 7986864231) (lf 7986864231))) (node (node (lf 22541666230281) (lf 3211639) (lf 1044916484390453268) (lf 22541666230281)) (node (lf 103915728511141) (lf 6346391609265000529936) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329702032) (lf 963865983540789294) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986913395) (lf 1269848) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911367) (lf 783715955829489692) (lf 13154058308) (lf 96217938911367)) (node (lf 64324987297813) (lf 524312) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287234073) (lf 1144037459110920256) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056427) (lf 1062946279485440048) (lf 2056427) (lf 2056427))) (node (node (lf 116558232961156) (lf 11544059948) (lf 891803991590617126) (lf 116558232961156)) (node (lf 8523341855) (lf 123155772080156) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 85221278679048) (lf 1843297) (lf 1843297)) (node (lf 3522833) (lf 1071984265065775208) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3473749) (lf 792710506137124876) (lf 1089541)) (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 622632) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 882790749048438804) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 109960827576452) (lf 3359103) (lf 738672808166719510) (lf 109960827576452)) (node (lf 26941189316623) (lf 774698305040252944) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972254741) (lf 123156980039726) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 17180917883) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44533509398541) (lf 1144003926019784732) (lf 127557308317776) (lf 44533509398541)) (node (lf 16577257623) (lf 17046683672) (lf 16577257623) (lf 16577257623)) (node (lf 2056413) (lf 1008922871206674508) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186097745982) (lf 1044942876092203076) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14429708439) (lf 4496818228) (lf 8560226095687728234544) (lf 14429708439)) (node (lf 680003) (lf 9371720695450234617886) (lf 680003) (lf 680003)) (node (lf 843877) (lf 698139315498287116) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 81372987424776) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 129751902421006) (lf 11074117765)) (node (lf 57727649128485) (lf 1144037461594194016) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 963864884029063212) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 738675561106538518) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217805837) (lf 963859940119330832) (lf 91270471270436) (lf 42334217805837)) (node (lf 131403384938639) (lf 9664299024) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098995421161226388) (lf 116553870311476) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1684411689229664342) (lf 1130537657895387172) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 792713258540826760) (lf 10603749406) (lf 130857722298476) (lf 792713258540826760)) (node (lf 1548443) (lf 10469310492) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 138552827412566) (lf 6510321693) (lf 6510321693)) (node (lf 17249067261) (lf 1062958374113345606) (lf 17249067261) (lf 17249067261))) (node (node (lf 1302683) (lf 139646432993332) (lf 1153029265337024580) (lf 1302683)) (node (lf 1026937276696404162) (lf 109961766567966) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892515) (lf 85221547114508) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 135249057988616) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3260777) (lf 108861583835156) (lf 9597689991)) (node (lf 26941055082509) (lf 954842291477086224) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879004368910) (lf 1135001672419475500) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 130307833233580) (lf 1130537656955863062) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 774704907479523460) (lf 5100822552) (lf 127554489745446) (lf 774704907479523460)) (node (lf 35737416572945) (lf 327704) (lf 35737416572945) (lf 35737416572945)) (node (lf 118211661586583) (lf 13422362688) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 1130533259983028262) (lf 2023669) (lf 2023669))) (node (node (lf 29139004465171) (lf 116561319460904) (lf 9445525689442251440164) (lf 29139004465171)) (node (lf 8389140541) (lf 1144000075715313692) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 698139315229851656) (lf 794719) (lf 794719)) (node (lf 3514795) (lf 1098992668690514000) (lf 3514795) (lf 3514795))) (node (node (lf 10551960965571011592206) (lf 109956263641123) (lf 8707908152260916215888) (lf 10551960965571011592206)) (node (lf 8486466154191170060422) (lf 954857684640038952) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 16845488142) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 7674737322161552801800) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 107761535320076) (lf 1335429)) (node (lf 29140078370853) (lf 963886879429279828) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852041) (lf 117653516058664) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 1098963530759962638) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760533807327459983364) (lf 3309943) (lf 96767089967126) (lf 79791760533807327459983364)) (node (lf 130304812916909) (lf 86871082516496) (lf 130304812916909) (lf 130304812916909)) (node (lf 7718232147) (lf 900815588086579246) (lf 7718232147) (lf 7718232147)) (node (lf 16577896691) (lf 16846225512) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206245908618) (lf 107212853215260) (lf 134153572876356) (lf 783713206245908618)) (node (lf 11363716799950764670996) (lf 117653516156952) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12691792317210438467608) (lf 13422395464) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852675792889672658288700) (lf 1098975076504469552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 17044108140563) (lf 900815593925050414) (lf 1107976775717814310) (lf 17044108140563)) (node (lf 12819226783) (lf 783713199668396062) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976450695256) (lf 1062934733338279944) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3277079) (lf 1130538761970434152) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 936825694213242892) (lf 4630585349)) (node (lf 10847144904496058220550) (lf 14362001475) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044945627757707400) (lf 15033172008) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282128667113555558440) (lf 936833944576983060) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9597722763) (lf 3506559) (lf 7674638250666331865110) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 95667175669776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762089264516544363790356) (lf 9372080992216517935150) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 792723704772952100) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035389090457605750792) (lf 878296495940796446) (lf 140751448047696) (lf 10035389090457605750792)) (node (lf 499755) (lf 711654506521411612) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 1008923970718318668) (lf 2056415) (lf 2056415)) (node (lf 141304358887615) (lf 1071964473856475204) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 48929945346069) (lf 5100822580) (lf 9445777897618454413360) (lf 48929945346069)) (node (lf 1728707) (lf 95668115193886) (lf 1728707) (lf 1728707)) (node (lf 843811) (lf 16845471756) (lf 843811) (lf 843811)) (node (lf 3490079) (lf 7674521149379438624776) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 8781388847497343172622) (lf 13221798021)) (node (lf 3154485291) (lf 17046683683) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 94563100786732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478797) (lf 1130500273559961622) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86321394720907) (lf 13087408144) (lf 114360215797796) (lf 86321394720907)) (node (lf 8781505959783715651726) (lf 123154966773776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426915254355) (lf 138546787221556) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880279) (lf 792724804284579878) (lf 16577880279) (lf 16577880279))) (node (node (lf 936845489248256136) (lf 1135014319085289502) (lf 134156391448686) (lf 936845489248256136)) (node (lf 2056383) (lf 7895981168451274506268) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 139654889193596) (lf 8389369933) (lf 8389369933)) (node (lf 141304291885280) (lf 1098987171132375110) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10478020865789331144716) (lf 116553870237760) (lf 9445669823322025230406) (lf 10478020865789331144716)) (node (lf 1026937276495052932) (lf 1134993975838081054) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 1062934733606715404) (lf 1990851) (lf 1990851)) (node (lf 3506477) (lf 8707601867903835865096) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 129752305074196) (lf 10134610055)) (node (lf 59927477723173) (lf 1143993478645219344) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436448785) (lf 9298122878036193493036) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 16845668388) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 117658683621400) (lf 140748629475366) (lf 25840603766799)) (node (lf 11879694508) (lf 11543085080) (lf 11879694508) (lf 11879694508)) (node (lf 1108007568553951382) (lf 622656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248985321) (lf 1130537658029604902) (lf 17248985321) (lf 17248985321))) (node (node (lf 46731190542357) (lf 1597480) (lf 1044925280483475492) (lf 46731190542357)) (node (lf 8389107757) (lf 954848888547278876) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 16845438984) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 138004547862616) (lf 3227913) (lf 3227913))) (node (node (lf 122606218043535) (lf 13422362691) (lf 1108019656671527000) (lf 122606218043535)) (node (lf 48933166964805) (lf 95661806960680) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 1130494775464869902) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 8781541966586139164680) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 1062924286098604040) (lf 90119)) (node (lf 8191210140077751713934) (lf 116561319460940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453641) (lf 1008901980485435432) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 891797947900542990) (lf 16443547813) (lf 16443547813))) (node (node (lf 13356032135) (lf 3482023) (lf 7305793440084505690132) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 702640711002193936) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750363153) (lf 139649520484396) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 13154607172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81604190059559036492267526) (lf 548888) (lf 127555160834096) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 1135002771930857496) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 14227767360) (lf 48934106603593) (lf 48934106603593)) (node (lf 1024123) (lf 891809493645049904) (lf 1024123) (lf 1024123))) (node (node (lf 83418980732527781374738436) (lf 900814488306475052) (lf 9445777891021384646692) (lf 83418980732527781374738436)) (node (lf 138551150084252) (lf 7896161312436369653788) (lf 138551150084252) (lf 138551150084252)) (node (lf 15101321431) (lf 792718755695558664) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 135250333057112) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3408207) (lf 129751768203276) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 14227767363) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 110514274869385) (lf 109956263641128) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 698140415546802196) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499207) (lf 3375485) (lf 127553416003606) (lf 110510650499207)) (node (lf 6936768500368374268044) (lf 79168327188496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 1135002771931103278) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415253) (lf 15972917358) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 26939175854093) (lf 963859940924637212) (lf 127556637229126) (lf 26939175854093)) (node (lf 1564823) (lf 1144030862041055256) (lf 1564823) (lf 1564823)) (node (lf 778323) (lf 117661166649416) (lf 778323) (lf 778323)) (node (lf 9445872513900345131196) (lf 891820488761327684) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 47830836371463) (lf 11678277678) (lf 9445831935316424818726) (lf 47830836371463)) (node (lf 1441222253865320508) (lf 10603528222) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 141302345474257) (lf 1130537656016338952) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522841) (lf 1130537662861443182) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 91268994875406) (lf 4630683653)) (node (lf 26940786663461) (lf 1144031961552699459) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772246155) (lf 783720898263105580) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 1130533258775068692) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 1335363) (lf 936831191771381782) (lf 1155085)) (node (lf 131403519221927) (lf 9664102416) (lf 131403519221927) (lf 131403519221927)) (node (lf 117112149942421) (lf 524340) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 137999715860516) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 97316511015049) (lf 107212987531294) (lf 16509747288) (lf 97316511015049)) (node (lf 516123) (lf 783712100156768284) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 17046683724) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 1130538759554515012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1261056275853262856) (lf 123151745310772) (lf 9445624786226239815748) (lf 1261056275853262856)) (node (lf 97926681115943860034904130) (lf 10603626526) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 792718755963994124) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 108860778528776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 8781587005880947834894) (lf 4764803079)) (node (lf 15772000427) (lf 1144052852273938499) (lf 15772000427) (lf 15772000427)) (node (lf 7449862215) (lf 900814488574951468) (lf 7449862215) (lf 7449862215)) (node (lf 68726792233005) (lf 85222218203158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293082253) (lf 107214061027352) (lf 135250937036836) (lf 95118293082253)) (node (lf 26941189365777) (lf 10469212184) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426781003847) (lf 1135024762163740724) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 1130512369261789222) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 107213926793256) (lf 6494001601647080685604) (lf 12013707411)) (node (lf 2056363) (lf 85766202359836) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 108862054031430) (lf 15101304989) (lf 15101304989)) (node (lf 3227907) (lf 1153059506604736582) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 1335360) (lf 8707908146763358076998) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 123155906297886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1130537656284774412) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 9076545756577952743432) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 5460875833932270125068) (lf 155659)) (node (lf 352291) (lf 1335372) (lf 352291) (lf 352291)) (node (lf 48933703852101) (lf 5100699688) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 137998239465486) (lf 7986815079) (lf 7986815079))) (node (node (lf 22541129293831) (lf 3277173) (lf 8560181044298291658772) (lf 22541129293831)) (node (lf 130304007577771) (lf 9297861653864642740240) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027391120) (lf 11677368366) (lf 14027391120) (lf 14027391120)) (node (lf 139654017663150) (lf 13959913552) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 96216999387271) (lf 139651063988248) (lf 140749300564016) (lf 96216999387271)) (node (lf 1466515) (lf 5100797976) (lf 1466515) (lf 1466515)) (node (lf 53332287332425) (lf 1135024762163740736) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072827) (lf 138000521166896) (lf 2072827) (lf 2072827))) (node (node (lf 85771907383428) (lf 954857684640227372) (lf 8560081975002093977638) (lf 85771907383428)) (node (lf 8523358271) (lf 117658213859356) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 891797947497889800) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 140754333728856) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3375445) (lf 6125057699778824273932) (lf 1335443)) (node (lf 1026915284114751620) (lf 1135023667417153620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1135017065582231592) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 738675560972320788) (lf 16577781959) (lf 16577781959))) (node (node (lf 900799099506311300) (lf 3473789) (lf 140747555733526) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 954842291477217296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 46734814781461) (lf 117659421818926) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 16846323828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398543) (lf 10469531676) (lf 135253218738246) (lf 44533509398543)) (node (lf 2023575) (lf 1144031961552699416) (lf 2023575) (lf 2023575)) (node (lf 1827037) (lf 138551887888456) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 107758045659163) (lf 2089087) (lf 2089087))) (node (node (lf 14429642899) (lf 1135014320159031342) (lf 8781541988576371720240) (lf 14429642899)) (node (lf 565315) (lf 7895981169550786134046) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 1153059502443986952) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473693) (lf 76974940848136) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 114358739402766) (lf 11074084997)) (node (lf 57727649128487) (lf 15033983072) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 94562295382060) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1107970730417373204) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 79169334018064) (lf 9076843001849941131286) (lf 42333143965709)) (node (lf 96218744414351) (lf 7822320286348798918672) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364932) (lf 963880277192015924) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798732086116386390102) (lf 1071946881670430756) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 114908697043081) (lf 963857187447791646) (lf 134155988795496) (lf 114908697043081)) (node (lf 1564861) (lf 85767007567900) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 138552693194836) (lf 6510321749) (lf 6510321749)) (node (lf 70927023611969) (lf 138001997561926) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 253979) (lf 1597492) (lf 1062957271447437380) (lf 253979)) (node (lf 97926681115943859833552900) (lf 10603724830) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 891797947766325260) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 129751499767816) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 91269397528596) (lf 2617434119)) (node (lf 1417261) (lf 79167521751056) (lf 1417261) (lf 1417261)) (node (lf 12322920481182422974478) (lf 963864884029259820) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139104127590573) (lf 1130533258909286422) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774698310208405636) (lf 13086752792) (lf 108862791794726) (lf 774698310208405636)) (node (lf 35737416605737) (lf 10603446296) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 1144037459110920244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310323415) (lf 1044926383417786406) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7748434236364146507923) (lf 109964249595944) (lf 792723700276658212) (lf 7748434236364146507923)) (node (lf 4362575925) (lf 85767007764508) (lf 4362575925) (lf 4362575925)) (node (lf 1135030266232471708) (lf 1130480481410842632) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3350935) (lf 1062963871671484496) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873420) (lf 138551552344128) (lf 1062963868517204048) (lf 990895282651873420)) (node (lf 1035945575462789314) (lf 783720896249823272) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 698140415144149006) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 7674728314962298044424) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 90169349013516) (lf 1106053)) (node (lf 1400995) (lf 138551552344140) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 109955995140136) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 1130533258372415502) (lf 7449927751) (lf 7449927751))) (node (node (lf 40133852274697) (lf 3228023) (lf 9445795896623801139220) (lf 40133852274697)) (node (lf 97318390243469) (lf 711647909451644944) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1008901980485582894) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 1007704) (lf 7852679219) (lf 7852679219))) (node (node (lf 6420178585566483398790) (lf 878297595318222876) (lf 127556503011396) (lf 6420178585566483398790)) (node (lf 11363464594523139899412) (lf 139646432968728) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12691792317210438565960) (lf 16912449600) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2072701) (lf 1130533260654116912) (lf 2072701) (lf 2072701))) (node (node (lf 954848892909928580) (lf 11543273516) (lf 8560226090190170095654) (lf 954848892909928580)) (node (lf 1564847) (lf 138548935098396) (lf 1564847) (lf 1564847)) (node (lf 70925010280529) (lf 137997836812296) (lf 70925010280529) (lf 70925010280529)) (node (lf 3195157) (lf 1130534363923857512) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3539285) (lf 882782498684698636) (lf 872488965)) (node (lf 10846892702916925472774) (lf 1008923975214694486) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1044949476249747652) (lf 14227767336) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908841) (lf 1130511268542185492) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3383707) (lf 9076536757075279380502) (lf 1006739467)) (node (lf 61026184060967) (lf 774698305845559312) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327403610133) (lf 9371954891426951331886) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676543674628493180980) (lf 17181925504) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44533509398537) (lf 1144021518205829148) (lf 129756331606096) (lf 44533509398537)) (node (lf 1107989973884518550) (lf 1144052852273938456) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1810587) (lf 14227767372) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 1130531062973005892) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429642887) (lf 13086752820) (lf 8781587024572645507120) (lf 14429642887)) (node (lf 1614019) (lf 783713200876404766) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 1130484879725854732) (lf 827459) (lf 827459)) (node (lf 3408159) (lf 7674512142180183867400) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 130851414065166) (lf 13221601413)) (node (lf 57727112224777) (lf 16912769148) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 11543150636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 747682760361295894) (lf 15772246187) (lf 15772246187))) (node (node (lf 80999653353768227677749252) (lf 1008895936393117712) (lf 96768029491236) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 1143993478645645328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9003002017000365523092) (lf 117653516156980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1684415537855905878) (lf 1107975678689460260) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 936828446616682632) (lf 13087522846) (lf 134156257230956) (lf 936828446616682632)) (node (lf 2056381) (lf 1134992876326158364) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 139652339056726) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002337) (lf 1130533262130511942) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1269907) (lf 109955995164736) (lf 936857580050448454) (lf 1269907)) (node (lf 954873085387358340) (lf 954849988058906654) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990891) (lf 137998105247756) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 140746616209416) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 114359142055956) (lf 10134560903)) (node (lf 59926672416805) (lf 963849490866044944) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 1144008871808434220) (lf 1712209) (lf 1712209)) (node (lf 138554371817644) (lf 1107970730551590934) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1171471) (lf 116559171977240) (lf 129753513033766) (lf 1171471)) (node (lf 11215841098488869093392) (lf 94563100622872) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804116066455) (lf 116553870311488) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001705) (lf 1071947981182058534) (lf 17249001705) (lf 17249001705))) (node (node (lf 46731190509587) (lf 117658683621416) (lf 891802892078989348) (lf 46731190509587)) (node (lf 4094074909) (lf 900805692481929244) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 1130484879457419272) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 1130537660848177232) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399830) (lf 109956263641155) (lf 1062977062656868440) (lf 10551960982613777399830)) (node (lf 1035945575395639430) (lf 1008900880973791272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 738675560569667598) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 891787498916200456) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 108861046964236) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 963886874261880899) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874249) (lf 123151745286184) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1130537656418992142) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760605864921497911300) (lf 3342711) (lf 107762206408726) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 9297870661063897497616) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 109962840309806) (lf 5839151123) (lf 5839151123)) (node (lf 16443662547) (lf 15838961772) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206245908614) (lf 900827138327379996) (lf 135253084520516) (lf 783713206245908614)) (node (lf 1466535) (lf 622616) (lf 1466535) (lf 1466535)) (node (lf 12691792317210304249880) (lf 7896161336625625464904) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 114852675792889672121417788) (lf 1130537658700693552) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 47830433718291) (lf 95668450983982) (lf 1153012772662607910) (lf 47830433718291)) (node (lf 17114325167) (lf 86864908582942) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450695248) (lf 1130533257969762312) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3375385) (lf 1153059508886437992) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3473751) (lf 1152998479011446796) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 14362894422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476249747592) (lf 16912449576) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282128667113555558440) (lf 1130517865612050452) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 3539327) (lf 882787996242837526) (lf 13624254603)) (node (lf 97318524510375) (lf 9371729694952907980816) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726248130400632852) (lf 5100798004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549861) (lf 882795697320525860) (lf 16980549861) (lf 16980549861))) (node (node (lf 10035389090457605734408) (lf 89620801290270) (lf 15570108504) (lf 10035389090457605734408)) (node (lf 499739) (lf 711654507326717980) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 14362001484) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 1130534361507938372) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48929945346057) (lf 116559171977268) (lf 9445831940813982957616) (lf 48929945346057)) (node (lf 1613893) (lf 9371729702649489375262) (lf 1613893) (lf 1613893)) (node (lf 876611) (lf 738675560435449868) (lf 876611) (lf 876611)) (node (lf 3522847) (lf 90169080578056) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3490145) (lf 7674593210272011567118) (lf 1105927)) (node (lf 3020251147) (lf 17046986878) (lf 3020251147) (lf 3020251147)) (node (lf 7449747527) (lf 1008900880973955116) (lf 7449747527) (lf 7449747527)) (node (lf 59930564993069) (lf 882790749182656534) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 95117487743115) (lf 89620666875928) (lf 11006574628) (lf 95117487743115)) (node (lf 8781505959783715618958) (lf 138548129792016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232775721031) (lf 963886874261880884) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023667) (lf 1130500274633703462) (lf 2023667) (lf 2023667))) (node (node (lf 936845489248239752) (lf 1144003926154002462) (lf 135255903092846) (lf 936845489248239752)) (node (lf 1466539) (lf 94568469331996) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 85221278965768) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 1130537660177088582) (lf 3162371) (lf 3162371))) (node (node (lf 10478164980977407000588) (lf 116561319460928) (lf 1044943972181147718) (lf 10478164980977407000588)) (node (lf 1630279) (lf 1144001175227039774) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1130533258238197772) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 6494001586253917896712) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 130851816718356) (lf 11208351879)) (node (lf 59926403915789) (lf 5829873768000938803216) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223377) (lf 123156845821996) (lf 6510223377) (lf 6510223377)) (node (lf 8523735147) (lf 11141341222) (lf 8523735147) (lf 8523735147))) (node (node (lf 2080514063) (lf 117653516083224) (lf 107763951239216) (lf 2080514063)) (node (lf 97318457409680) (lf 1144008871808172056) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108003719927611542) (lf 138546787221568) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105589) (lf 1107976778201088038) (lf 2105589) (lf 2105589))) (node (node (lf 29138736029701) (lf 783720904101576748) (lf 1062939679261392932) (lf 29138736029701)) (node (lf 8389107741) (lf 963856087936237596) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 738675560167014408) (lf 6376054815) (lf 6376054815)) (node (lf 3260681) (lf 130852286480472) (lf 3260681) (lf 3260681))) (node (node (lf 855771350710796430) (lf 13423370312) (lf 9445795942803289505896) (lf 855771350710796430)) (node (lf 57729259987013) (lf 900815587817930792) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 792718756098211854) (lf 16443613413) (lf 16443613413)) (node (lf 3440961) (lf 936823495189987336) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p39141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22643f452e58c7a4b8e11d92e18d2221ba3f2c8a30fc94b7e04f8815902a228c3bc52dd804600a408c52db89764b664568833914220ca96bc05107b51a862f087130d42152a96ac20b24b2089a969c38b07494b4642c859ca59f0dcc1d343cb875e0f2a966c8a310294b2e96592cd21ea091c87052cd84aa093c86a52cba1ae441c12590eaa59305f483952c78416088a38dc7070e354b1603b80ac8d3f1c4c34f52c3875e179c20883caa5831e243e252bf8d1a098c1b5428f851e0daa34fc69f0a954af62f384150c7d4aee0b2819081eb16441d0874481e303c400c80f4a4e749cc2ce52b98e2216343788742a56f073c1c8810503f14a9e1c592a6a56b1b1435e85e0a5670df4333871ea513167c939c3a924af217c43088028407075410152518e1e15a4360872ca0971dc43dc472b9a26356c3a68d5883331c3c394872b0d3a17fc2f041938326006c0cc40b58426013c3038230816702d400b80b290fb01dc059476580b60f5a3b1c0150eca1d8a3d1c0bf01dd047e042811e8a3b167c39a83f7916a215a1f8c8a10f45047e1dc84f70c5e0fda048c39f0e8d023e2fd83d4811b17f4324400980c60194033800921420cac877400b8bd2088a004c1310246018c032806100be0ee40048e512086426c84e82c50c66047c1fb858f0732080a004c3b9026204cc091806500c2017c004800b2206413c87883f10c66495a005c0090262023c046809102460194030805f00160fc443e90f90c561474940842321d921f602f8633255e49cc19a905320ae416430792810d1a108c327904b24a241521f8c3f1208e0b3487c43f1858e0b1482b400ba09243ac88582d524e50026099806500120cac8784009811e0234048812300ca018402f8009001621f41f892af24e6414a43ed29121e90fc6162905308522bca005c0090772023c046809102460194030805f10fa002c823851d023e43b421181b507e1002e091805f0c66002c939c6330772495e08f81b507ed21f60048131011e0234048812300ca018443e851d24e521f6162863300be002e940821508464144825800b10fa495c82284552082415402c82990c0608ba004c3b90262023c046809100ca017c875863325220fdc9409107220a136c211860d21fe002c944800921ae12ac83892b182ca4a2a264c39b0e81131626284c90a954abe10a862704894ab63068640a51300340009288a5570c441b552a980b60652953c3750751211e451886e8ed31da4423851aa4eb09bc18047478e221d1a28ec05f21e64a4487a83b9024649d487c862b07ee13dc28e860f21f549ce9398423091d49d602f929121ea18341dc81230a3a0fdc2e285cf0c5e43ec93a8455001643dc86a82990ce9147602f929121ea179c26d851ca54b108c940451d8a3a18fa951c59509214a861db821300ba00ca94fc4ab0a354a76212928ea53718041ee5299a52e18fa3cbc8a50f2d386e70d8e190a954a5e9498870a52b182402e83d8830f21544084009896a00240008186a52722943e1451d90ea1da424888470b2a1472948c429251f1894940528d82ce0daa945c0590329002e30685e70016000443e863f01a21f2e43c82230edf1dbc3e540c583b2031292bc4b524ad0b0e16182bf06d5495e00680010bce183492b52898bce495e31f924d0799061e28d9257108a22940678797030d4a1e06780d116bd494622a9250a50b2214423528387720fc2940c3b907e549fe315927d8c660b62938c3b924e149be9258dfe8f6b49bc3da527b8cfa0b7293cc46d242f1dcc3dd4829a42e20a293bc64f0d1149d63079250a4e7412c87f82c521d949c631983f2a40b159c902526f916e215a936c18d031600ca935c62f24d30ee41fb5267877218cc1fb5265901a1e2644c878890fb18349284825916e20923ccc8850f311fce44c887c8eef1ddc3f952638e1e1caa930c8a51015497e00680010bda19ac1e5925d90fa22644064839916e20e292dc7ab10b11dce3b988288fb322ac3ec483d915221623b8c771107949260e99248a4b3204442a87c8a4af003400083c90a36495640588a51089494e3f888a10f5949262b692488e831c443a05251801a00042f383cb249f18fc926c80b114a21c2925c1d503b20462924c38503dd491e3278672a48b1fc445088aca48718a4344524184c60b6291fc5c50b8e1a2291ec7b1116148ee19b835f05c148e610b821906d548de13182aca46b1f344518808a4670bd4568521d8e0e4872918d221074d48be3b98791027548b63fe87ab91561eaa3c9d22107491dd63ba8792a4570454102522982da080a913c31b0ffa1fbe45587eea44b0eec1de854a96f70dd41b98b7aa44707342b081e0a44322a43fe521f832a07aa90ec5610e39486e30283daa4331f04348c8a30f991a3e34785cf0d21047608e8021023d21961d288058eee20123b0c76110ca170a3f0c7e10e69485e44388ba8fc322ec44387e08fbf22dc3ef521582ca00ca909c1d50409484625084d2915322ac454520f8ff6483645b87b4a41722f43dec8610f7922d645b88b4a413170c43788a310c9481e1d488b5116e1fea902c38103dd1ec63ba87b0a407073406681e30f1f04ec3d588ab0f1d0eb62ba859e83db074c0f643ab875a0ce41d545a3839a15541b981e08b43073c2bc838d03ed14862d185210b41480632c83650a95) (ReplayFast.packedGroup 6 0x21843fb482390c2217a3fcc86110451e9643087a48edb1fe43b647ed8ff21fb23c1c7f90f051dae42a876a9037215440d478b90aa1e2a410c88710411f5e44387d68f23221c3c847f191421fc23b3c8ab0ecd0d36455834c817722ac05d481f9156207a424c8b71091214e442889a905b22644164787914a1e1a3afc8a30ebd1a6e444869a8b8721b42e1485190d6170a427c8690b8514b6429852c909b2134296484b909e14b2424c8490a591fde428852c8ecf212c296434d8fee0d3200ac76700291d7e3af80148ed71dac00a476d8eda00529bcc1d326f14f6e31583eea7b3159c983478580e61e129b2c40b26c94cae1dc932a8467084c11944a38e26128a111c5ef04454ade2c192b68ecb0edc3b2529b876e4a6a047c3b7011d4f5e313808ca40b074c902416f83ae05ba351c7130d451cfe388873e8e871c443a147458e221d12122c215048911261dd844883d3074c0f441eb83a607aa0f8c1d303e108c61098230845b084c116422f842608ba1ebc3b707ad0f761db83dc8cb31c5432c47298e1e1ca2393c70f0e4d1c96387872487eb0ee41fa44a9877a12a2115c213045508060ea8200840f075410341ff83aa07fa396c70f0e5948761bf921c87b30edc1ec43d5876e0f5227bc62f09ed4dbe03f936ea7ab0e6c95c40f58e2203d294ac3b725294f4e25084f890fb051c43e53d1821200ca9dec415277908f6309820d277608f29e7c5e710224f1a158c079042a0b1412242ab85560d4c15853cd884e4a0292ad2d724aa147a9e5c14701554f2603d9268a66f105499b53c7808e4cda972c24f25c94f1603d92ed8c564a02423c64f0ce11f3630887cd108e4c6244ec60126e90b4e44e881a85a3085497682d105a64b8a9e1c8590b351f563fc87d4a78314c427c47cd841a1f3411e52e3863e0daa956c24f041a4ab415b92e2a67f093c32052e5841a0adc9724811a67e20429dfc58d01214ef602392bd249a4cda28ec5770a394eee970863ea7731d8c40b53b7842a091418f82c2a76b2164418c8ab10614cde1d785e7266d4ece032863f272e4eaa9d8d22d07454ea61d893a8a62f021c93344cb89964c5a1e6c3af07994ebe106823ca75b049404f53ab8072070405053a989c60f9a99dc20d26754e9e3099356a74b02fc2a553a3810249a29d0c5e7273f183431e539d8262027a9cdc5e526314bfe32792fea73319442a553138f064c4c31e5397a6261e0a9cac6d701414e4e977809a8f031e0417b88550fd54e4631283f9250113de1dc808509ee0fd29c7c62507e70ee403d83f2a71b1884324487b914a21ea9c5c5f109721ad2441c89911054e2613c85ed08aa4dc23f2c7e505ed4e1e09082b305ed4e1602680b08feb22dc3fa834c8f3b1e74442877ea7074d240ab5357841a09349ab53818bee02929bfc5d70d194df61dc8625085a0fca26cc04d0155135626a853109b14dee37584fea68f4d1c96b43db876e0f6a9bcc56b03d54dde2e3868c8fcb1f943e6479b808e12d40b083cd03522024451879aa6eb0edc02b83d8a6e7206c44e86d4a6e31934335536f858a4aba9b6c5d30baa00ca9b5c2b302354d161d893350f0a4d1440d5369877217dc02b842507b14d9e32786890db71b6c2f0536580ce4d4a9b1c4250c910a3e14e828e90cf229443385c28db3186c1d8933509da206c36c889d90aa2272449c8a311254d8605e814302354d7e01480f2814b193c33a40a381460004052535d875e00f41e6535b8c9e1a32974c7ab0f6d202e135836a8daf4ba440546d383ce065a2dcc6d70b721b4a9acc03d25ad1e16106861f047902ee3c280baa6af0ad411d5355856604829a9c3b10c3613841f35351858e4aba9a7c86f0c794d361d0859104054d2e27686950da921e643c87d4a6930a6c146836aa68f498440b534590aa1f4a9a1c81b267f4cfc31c5341853e03ba99fc85510ed4cf6966886e81d70a6c0f380eaa6770adc11d52d7875e17c425983cc8a030ee421392d689ff13fc29c8500a4e3021c9385339894213f299bc4b50799486e1db921a90f31fe443c863aa66b186c27683e6a6674c64033887701424cc642a8780a65f012c0a0930c80df0834037478d91321e32996c017037101be309806f04790fbe1dc83eea65702041f953298ac64c9e2c385aa8d9f170c3678867114a2252664cc5919920df46274c5986ea0dbc1b88c58a64b14d4297839b0e85132637284c8a647084c02a822aa64305940c7467b8ac616aa33bc67b0b8e19da98fc7070aba03449598667050a22bc3edc8870fb54c760f58165243d4c6e23e8b1ea633184431f42338c1208ca98bc4c70a9503ae05e80ea840b0d541a7858b04090ca637f85b086470ca4191836aa62b05940dc47e1857a1c243f053138ff221e2988c47d1a85088e105804104fe088a987c16503291f2e31f820b04fe01043e5530d817a03ba914c1d52452152a984c18b261116ce1db856307b916c62d9852f0b614c2e2c784f8a61315ac0f641ef83a607ba983c58b0b554c1605e80eca60707640e980ec8947128c351488b914a222a980c0bd02314bfe39c8688a5fb085c1328032a5f70b2c39e868aa5f30ec403983e6a5ef1f1c447c885111d4bd61aa8365054d4bce02d8190a5e3085431685e0a5df1a443bc52ed8c5a01e412252eb813e1f0e3e192e9914a1dea973c8730fd3)) (q (ReplayFast.packedGroup 6 0x133aa9ec3bf02e21342a9dc681197154e63fb88bcaa6f1b0439455358ac654aca99c539099d54c62c385acaa5f548c22c552d82224d12a95c5630b5954a691f938caa4f161c27e5525aa36070aa91c8210f5d54863fc88b0aa3f181c116551d81ce07baa8dc7ab0f41546626984cf2a2f016c9e355158bae19c2a89c059045554462fe822caa1f159c0f7550d810a4a0aa85c39725c60b8240ac0650816187c050881507cd54262fa94808a3f12d428f9285008e203ca3753f3885a4fca9b1c5fb26c5541e030812b0135485603e9214aa0b187c11d5503a90204c49755501a66221dca0654ff8ef21a44a7d54fd807604c497594d28013028400480a2a9f7184c03293aea9f3027c9988877263153de2c48742a9eb02049765395a72a4b5aa79c03927561b5c99b540b8972502a85bc07f216d53c6998887729df184c31f54ed8c2601843bc94eb8d224eba9bfc5d126fd53a601c841728dd531630494c4a9cf094c2f9831501361f0c11254e580b25182a21c5f528851b4e02986d2a9c7182402e8230a9c30164a3f54df88f62cc2a6ec83b09dd536e02b83d6a9b3027ca6bd33110ee4f82a6ac5e92631534e2f49480a9a3182402e83dca99f028ca08d33128215336308840d0076532e2f494c2a99300f405052998bd2183494c9480a73f17a49cf54c7a6264eb601b80612759531602e83daa9874c4c04f54c1858a4d82a5fc2bb288152f62119374a977179ca5854b98bea51baa5bc5f5258e09bc98654b58bf610bc9ba54b380ba518290dc05b243552c61e683cb0aae1264425c45b1042212aa57c27505ed52362fd948ca677186499d54ad810e4a72a55c61910d952a6042928ea94f17d41e554958c4a5252a4ec619006e0494a4e53ed8bea4fb2a52c42f0c91528e25a9464a943186411d53b7810e4edaa4fc61900ca04b4a4ec2bb2937027ca4cd2ef0475525e0a88304a92b10a499554938c4a1922a48d48f276e1714118548f852a08aaa46c42507b1522e3198244a913205404e5487880a18f2a42c451184d493e92783caa90701d40a080bd27a152060208275258d51fe3038230a5cf0bdc9738640a8fb14bc27e547b8b8a4a02a3cc077016151de0279460a8eb17f41175473849e501497092bca79b18cc9e654718a7216aaa37c4b5079951b612a841528c951ae150822aa8d3184ca25546789c6100c1f354658bea4b1c92c83cca8c74a6400554618bfa08c2a2fc051086202baa2ec297045d4ee60de93a909c61da63b48818807f058405b803f2771516e03b80aaa7730ec49dc93a8a8b3013c11554578bd24a62a2ad29310e218eaa29c079015551469498224a89f01ec9be544d80a210cc057544b809217a431e887125264b1ca24c26f265d511e166811aa88b17a431f544380920f342558194a7cf184c9f354418c26094411d543f8d221e12a14c04728514f4630f80730d224dac11d52e582ca4f4498a50b785aa4b9285ad0b509c642daa1ec87124c211f496153a980e24ea2a1dc69525ae1b54429880ea87316743b38858a86f09ac2f0543582de00caa19c4cd07b945ee2e78670a16745ec85954318c424d6a932c5ed016e010c13c80db24ca0f2aa17c53909a150b638185b08c87093c321542b889e4b0aa14c4b507914f2e9e59044a84f159439254258bc64d0aa11c35303dd50862f18638a7974f2c822807b21ba118c934862b21c9507e42487a8a83b18ac934541b8ac613429f3d3e727c5190e32193e2a8334984a0bc8710c8150561d094138b22484aa08c8770c81190e3488642a81f498443892bca81b179431f53dd80864f72a05c5f1079945ce8b784e522e550265798c2b03462e8aa03c5e71149501615a823aa80701448c0c5fb07b142de2769180a16b42d427090b6a8030c3c0b753ff8a7616aa9fec079263945ee27184e522f54fee416880c8c8721bc320c6430b6a19029fcc58b04014fde4378638a7974f2c86e521b899a486a9fac07b25054fce03d922aa7e3164410353ef9d823b0c2a5523b872e48ea9f6c45107954fae2fb8648a7d349349f053e7a5c24f829f2d3e10bce011c438926107994f8e03582b50c2608ea9f0c5e70c794f7e31583f4a7bb114496153cb88c2436a9e3c60107b14e9e31086490eb248fa9cdc0dd00654d5e1cc93458b16484a99fc4510086179c92792c2a66b1d642d853338ace07aa82ec46108be417298fc53909a54c7616392e58c5a0912959c5e30c754ab631983f4a45718941fa479b837a1e6a90fc0752501480e2069332a403074c98e48b783a6487a455c37b2405229630992e49147184c95648a18c264cfa36cc0710db1226e1be931e91331c54900488980ea4f2a443c4092735221603093a690db01949ab40eb828603aa435c073268921a61d8933490c3059c0c7400b8416002a42fc707256507860e681e083f3073c0fc47218e0e1c82110c20b0441089e1058226843f082c10f4225841608920f1c1cd03c507960e681e483bb07340ee41df839a077a1e3c3af078d0f261d783c8879f0ebc1e741fb839e07ea0fbc1cf03ed07d60e781f4847f083411f4237841a08da1f3c3b107cd08ee106823a8473083411c4855873a48aa39bc7090e6d1cce38487328e3b1c1c38e471f8e0e1c7a39ac7090e69201e20a93c68f7f201c3df47b3900e1eca3d3c8070f4d1e5640387948fef) (q (ReplayFast.packedGroup 6 0x19c1fc95d92baa3e847ac55d987f23e846e755d584f20bdc3f3887b27123c9c7d0c63326553dbe01a85490a7e14dc2a28ddd1b7e3b3c0988f6f05ee1f9c3f5887b26624e2475f805b1c5e3674004809b07f2019c7d04d9d83760cac72a42279b3a089c73d4fa1a6564fba7b7c60b0c66189c7608ec900ce178c20694c29d9735fc7aa8259048a189c7644227844e36747658f5504a6095412286271b313b2e7658d9d1d4a377411187c50fd23c540ec81d5024237ca765c2271b3a3a946ee8dbf1ada094c1aa8365055a07640ea8ecb17dd089e1138dba988f07640ea8f6e844f24f4028835506ca0ab46ce8ea50c9a37740ec81d5044e311c2f782230f8a1fcc3f493890cd6576c78a8f6f1c053c5615c812705ed311e0288ebf15ef11545f9422780a2089c75f8455188e0adc78a8eb8844f014412a8247044e115479a92af1dc1089e12385ef009a193401a81d316b619ac440876f1e2a089c57b817b1c613bce0908e1a9b3b3a940ec81d7254224f402c804f06aa0d941568ef31b9635b46da85ed1b3a370c122860b0c4e376412c95d49b3b09346ce4ef383b2075413c8ef308aa311c78a81212bd53c56623853f06b6091431887470d0231da779c2791b163bcc77082450c4e3cd412c8bf89de70adc1268bee9b3b0adc30c806504761f3c9308983a9d2375249ec35506ca0ab4af18d9d06aa0d9415681d706b6076478a8ddd127a0b6410a95e0927b37740eb81d9130624f47d082b71de6085401985d3048924f64c181d903aa04840eb81d92bd6085401983b712793b2e15c81211b61377676595d91bb93b2e13a82791d9557aeaf582b9056a3bdaaf5c5490a7e14dc2a28dfb056e386aaf4c1d903aa048278ac35506ca0ab478a95eb1b8d36761aa8365055a367478a8dc72bd257ae75e827f03ae07644c5845308aa3c2c78183b7006608542e68edd07b210c46c3824912c957a61aa8365055a578aaf2cee1056a380aaf1c1d703b257926cecd9d06aa0d9415681d703b2578c13b82792bca36faa4dc1d903aa048492582b30246526aaf3d2ef013d579611782130b9600caaf1c35506ca0ab40eb81d9132a57864cc8032abbb0e341d3498b83ae07644c4898b0065576eaed8453089e372aaedcdd308aa3caa49ec1d5131624f40828e0308aa36c27c8cf3908663d567aa824704a6360a7aaceb9049a35fa79ccf3904aa093c75c4f399d92091c7774e158292492a6cec1d703b237746ce803304263b2c13a835506ca0ab44ca4d9d86aa0d941568d9d1de637740ec81d5076e0ee479c8f550086187c0398f911d9609d42fa8247258e38543e04f918b9608ba70ac691280a08ec9aa8e149edf052408b4d9d83ae076410a80330b96576c6ee8d9d045e3b2a6cec3b71e72172c3168275131611447b795dd1f2257841298649086a3672af0c27512cd577612a8966abb75774aed55df84aa518aaeec2771331576e2e595db04f22662aedc22f1b7d260e0eb81d9130625fc01955d984ee36faaebc123249557560ec81d72542372c02780591ada36d420c93e50972547c6f255d383b207540519507024604646d855d1834607d23b4c4e10ed24d4aae7c0d503c5573623d855101aa078ca9195b4ab9718042ff84ceab93163c37581b509f9571e38a95c58caa152aae1c217042a0b5aae0c56b018202f42a5835703dd56fe2aa9542ab7b49240299184ab7706b40d98032ab7315dc38481cd0aaa1d9aadbc26905b956d62a8957ca4130bc404a813e8cbf199432f9208ab5f097408095aeab670e642c781b5040534462b985771a2156c622084390c4a49a2ad7c2e70fc30e4c34087e0ab5b0e640d881feab5711fc2ba85552b52496c2cf433d8a8214ec27e42898f6a1672141c289067a0a0aad4c37b019a078aad3c56b0eb61b04ad147218ab21abc39092d92b314826904863cab470e1439455998932142425f55858ada56128c2c56d2b3145ae1b882e52b453f767ee918504a245aaad2c607045d0b7e1cf92b885b70b7c1ac82da90bf1544aa5885eab47097414255a18e9216c2acfc8050a5956761cf8744ab371d6c2d85599870a07b2acbc25d05ce226aabdc4a702dd22b6abd88acab2b0e542c28734ab2716242d655918c0608baac7c1510b6149ee07b927a8fc71f8c15e558d8dca1d0a3f1c7bd0fc5562e2b19530ab1305c40f455878cce15743905585870a498aac1c5890eb216b2ac0c55d10bd55fe37c84feaafb111422d45af8b0e16baabdc833097d55e61c78732aaef0de4357871caac315941c185890eae0e6c93187430e8a19b4ab040df81ca037aabad47109a5037e06f8032aae71b04ab555718c020f6aab7c7930e3955b61d292210e3d55ae1c1875b2ad315943945567888a115aab2c5890eae16b2922c379248a1c72ab1c56703d955661c09558aac318a40cc555f8b1216aaaaec4a502dd463e124918e8eef20dc3bb831caab71ecc41b55598ace5472a96c5832a59555e3018230aaab49242b6829f24c5554e25084faaaa3039c924554f81ce07a2aa6c5652a61545622284708b931724a8a554b9162208c2cc552d820a07ea90bd21708e11cde1ce952c89d704142c187090d0211c4413882b0ee61d9c3df88bb03f613ac39b5549905211aaaa3c581088a5502aa2c6810e69550e0bd81e0a48b491418d55418e6a20a4238553f8942) (ReplayFast.packedGroup 6 0x17475e52d58c1e18fa932d501013d1da62598768a4bf3c341dc8f07076e3c0c29f85370a8a1c0437d8f1d099e3c8427c84b309c228827d0c1d703b24db27bac4691bfd1e763ce8f069edf12d46184ddd9e0e117c785479d9e1611846ff41a98f3a06a24c1c9830445359e20b8f0c817302e47414899877e0fe444c92d5079524f609a8451156d02e605c8e9e844f018c0dd809a817324f41aa8365055a14dc2a280b9044e359c13c8ddd00a201342688f7501523e847b78f3124be3cacaed8135156d497e21a842b1e6a1f2c7934fa184f211546368ab724be049c09a8ded1c2a38f27bac5450a6e014402684d11ace09e47d0845518da497c7208f7525da38e292fc4b51d293e860288e868f9717bc12a861108121f2a7c5c0b7024e036a7bac3fd18cd37761138d7a9acf00d46b68051009e01346e58ddd1b7e36d46b38dd91eea576c6da8dcb0a6e15146ea84d1096a31b27bacdb51b9614dc2a284352522373c6ea84d107fa12d46904d6784aa002c3e48187266e3752629c3ff2631089e1138dba9197019c0ec81d502420b546e184af849a187ca4d4227817224f401a835506ca0ab40988227095e232c0338c531ace3844af482b305aa3bbc126861f0476526c3e7840125263cd4111805d1d91359e03385e304b21034a7c4c5380ce0ec40988279006a02dc6298d671e6a017402d8ec91c8a082c12982230f821f143e4875f0f124cc406b81730135359e098840105f1314e2f18259081a1844a6348cb806a232c09882791ea209646b3877b0f9e1f9c17b82b318a6016c71c95e91c0e4f8ca838ee503763d761958e6298a7314c7934d678bc615240eb853f0a6e15140ec92612526088c9f792a11e4e2bee22a84190795232e13c81d903aa18ac94083f90846232c6b3812105aa314c79a8ee104b22bea6b3c2791c06314e22a8c72919704c417c8f3504b250449d644af844e04c413c808b127a00d41aa8365055a12bc22995db1eda017412c90dd0416534c3e087c50f921fa499882f7056657a40ac8e0b00c2232ca8344af826209e4045835506ca0ab42574afb80ca184ca4d4a8387f2107ca7a8f5093071f249988008895f057c55b4227826209e405c893d006a0d541b282ad03a6089c10585ef04a652043e087c926621c0425789830762019ca81809b0802101c7958f7500b638f418a8b5918a2032c0b9875e93071c0412985ef29021f2499887c50f121f04105813104f2022c01a835506ca0ab462983f91306026c465815929ea2bea465c03503a62adc54188cb08a6576c065805b0ebe05cc71e4983800e018406d84531305314e12985ef29021f2499887c50f1204c413c9503275a001c06d84532bb6382c7a5842529e912be11382530bde52043e49331017224f401a81d903aa4a446299503275a019c0328e07095e3b92629c53706aa1c04396827906ca0ab457d840b1f06314c3818f8a98a71c646424afb86aa09e41b282ad1eba14dc2a28f4d082e3c9c02d8e3909a60c5425b8c5295ef2bdc7a5841d1e992bde203840b1ed1260e70594f51e9522660e98b5b0a6e15140c284d118d922061e586d7013d089e113827901160d541b282ad11023d545fc488186aa0d9415695108fdb07640ea84af85aa0482113c27906aa0d941569511044d0be622a9264844f0d541b282ad0a7e1514195832d1caa3b5c76284fd09ca06fc57d40b986aa0d94156898305f2094c12c822701723b3ca888f94844f36fca888dd8817314dc2a4893d0a7e151444c836506b6089c16c898305f2094c12c84af05ba00d41aa82ad02622bdc74d80b908aa576ca4a8f268173189c13c853f0a8a2adc05c8f27079f0cac19684fd24cd02e613c81d5175a074c5ad81cb0bda4e2443f88810f16061c3f683cf079602e41fc92811acd2bde57b8f350bda4e2422a84011abf21fc0c383ca95ef09e4195832d2a2214fc1ef85450a063afc72a8ed708aa13b463744af803a007c1b0854500ba12bc76442f993060d941ad822705b214dc29f85490a8a226449e801d003e0d8457b82f9077e3dbc12a8d99095f189c2fd832d0bc21c0435142f995ee35b413c8d5f06aa0d94156893d06b6089c16e8ea5006a072c0e981d903aa362c2f6938908aa21fc4408b5b175a1e2c0c387ed079e046405cc55b01ee0acc09180db05f202e41c683730b0607e43db87ab0ece12bc0f04af786aa0d94156893d06b6089c16e8051009e377457b81492bb631ca57bc1d903aa0d941ad822702320b724c1c36506b6089c16e82b3127a0d5415681d903aa260c7d0803515ee497c6b68051009e372c6ee8dbf0bda0bdc96395d7a5261f9a92fc27905ee1f9c43d92932712088c7b7cf6f00ba01446bf4f6f9b16013c75f4af79bc2368413c805115ee3cf24c1c36506b6089c16c82dd056624f401a89831bba3dbc2f792c70f8a1fa417b836506b6575c16e498386ca0d6c11382d905ba24f41aa82ad03b207544c18fa1824604624c1c05903b2075c95082b3006a3e8492f89832bb209e417b87e70fd621ec9989389013638d40dd95e18656397aaeccdcb080257624c1c1d903ae4a844c1809ea4bf378479e827915ed3e860ec81d725423e8492f49838ef61df493087e905ee09e46e58db50bda260a92fc06303b2075c95095e1065619346dc8e5f04f2115492f55e180c657561958e709f43)))) (q (q (ReplayFast.packedGroup 6 0x75c29b854503b2311410992a10066362c02c84511aea36542688f6e988b02e45418c450c9e17dc1b28355054e19d2622cad31b0625ac6b68a831d060d940eb835506b6076416c8da1056e58949508425054e35fc13a8c44ac4b364c6b68d8b08a23292a14cad31b0625ac6c98d6d1506189405c83b91d060d940eb835b0a6e15140ec8f5504264a84a728d8b1aea13446ca8451096a32ac16c8da1056e3282655c5f706c2151432785e10e021bec3514ad3950625ac74181d70a6e15140ec95f3195609347aa8dc31dd24a84a728ee109a238c47758451096a057c5694cab9d0625acaf98a830c4a02e42fb83b906ca0d54a148dc300ca58946558eab1b96027c3bd877924c21a4499d8de10c9e19d433882a71baa084c96b85e10d723792b15c09f25de4ceab12d42912d6374c20e8dd4a8532a0c9c89428a6c718949b154afa95e3afa9c9c06527264ceaa14ce8312d657cc5418625017217dc1dc836506aa14dc1b08545195650a432786750ce20a9c10985e12be31ae435186f70e5150a601b83b903ae0764af8821300660164b128065013e1dec3bc92610d224cec7b98f3d1c921144a148f7eac4b57c40ec81d70772084c01980591dd23b8471884512c461dec93094291dd5588e051961b83823baaaf8c0372be23ba47708eb92a1257de92c93ecabe300dc032809f0ef61de4949869126763b3ca848f3c9c833ba47708eb908a209d46334caba53a2a0e1ef896b032e3a0c1b281d706aa07646ec8d991eda3bbc01b8131049a01946558f951c823cd495082a71d9209d455181591506540c2da949a9c8301941268131006e1144209809f0ef61de49308691079616d4436823b2bee3842655c065049a04c401b81d703b20adc99d87d10fa61fa499882f7013e09d42098ec925423cd2601c4171ef125ae0cb896b1d352d1e1958e6a92d71bcc74180b906ca0d542fb961b054e25ac6b68b472c4a363c6d0861703b2075c9508d8b0086365460186fb1b51300e32483f909c22feea1d87011b492d1e6d081d903ae4a841b2835b0c4e18943118fa11b060b6402c82b71aea36a46c78d8b0a7e14dc2a28d9509f2134425a84e1195525ae7418e4106ca1bcc1ad82dd12d6189c31295eb2c520934604496bac463a0c72095f106ca1bcc1ad82dd03b2075c1aa961b054e4a847558213017217dc0e985370a8a589412295eb12d600cc02c84d12c5209340328b4717f6027c6018779030a1a4472494ab1bd925aeaf5896b049a58a677b8ee52c4f11a46fd562588521922b11c1d903ae0d541b2961b054e4a8405c85f707f2524c93e4e4186aa0d94b0d82a70de60d6c72083f927ae588616c95e89d5700dc01e8dca9c8307640eb835506ca586c15392a10de63a1c01e9621102e498438094e51c823aaab10cea5292a3a2c30b81d703aa576c26d81b91ca2138c74a561f957a2b34b0ec2e515713906a0593591c81586e05c96110ced4b0696080daac330b74122561186aa14dcb04c7030e021ca2379c0b90c9e58243799610ac2f00ec01b8dbeac2b1a243aa958c8de717dc339862106aa14fc1ad85370d121d5439486f30e85584e1299508ac23065c74d560f80b25692b06c01f0bc158260cb96091d354b7e03392df26c9582e3108688ac13188405c864f0a7e0d6c37d94110c4202e4327868901720d541b282a70c06193c3aa8670ac07138451f527da4fa100420b8f4ca4fb3c9c2058f30832f02e41b281d706aa07640cb927d2c064a8415395f8ac070fe497696032c0f108420c8f30ac07363c1ff8d8aac03580420c841f1e5558066c984111b15534e210841f1ed149f60cb83f91d065804b018421081a3754b028f7f24fa09647628e0d04ea534caeb8f14ac0b09642a4853f0a6e15149f78f590bd2534c3069454ac0758047418d6d1b4235fc30685e904aa5154a695601832e075c0ec92a12c02362c20a8d94ac0307640eb92a107f23a0c12c8419081a3c9cb00927d86ca0d6c0ec81d5024249f499556019e7a0d941ad82dd1c060ae460455ff88d2380a0cbc1971d2957f67bf93a11e6157ee0308e0cabf3180405255f7856657a2afacf27299a3afaaf9c1370262374aa66c067299957c609581311b6157be0af924aaba701cc45254118e861a2272fc25529a5065e74181d703b2065c72f8d6d1b164a846bf825529a64a4c43881d903ae4a846bf82550c81397e74182592822372c3208131006e096443b93310012027c0df80651cbe0cac77054119d0609640eb81d303b24a84a088dbf0076190443b93312ba606fc0e08db91b6a505e02d9320a8230964a0894d32526505aa08c13103b2075c9508259282200dc004809f037e019472a832b1d7157b60518009026e374a0cbc1971d05576e03383e6832f065c12c9411032e0964a0c8259007a179c40383cd095657b4098809f2bb601940e981931c61576eaed95ed83a6064c6da55db83a600240df81931c4f0cac71341978bce35b4021819704aa093c6bf8d832bb6201c96b8d7529c23692aedc32d1b52183c4084197832e183c3098da9065a360a0cbc0430bce075c0e9863f277a21c46ba926125260f34a8484ab1afe01640cb55d98c9e4bc2a83c24b1d7923ee0eb85370a8a076478195011c66134425a81bd11f623dc019550183ae074c0c754f989fa49a2a63c5cf0ce94db62f385e91e06) (q (ReplayFast.packedGroup 6 0xf260c08720843f10b490f4197832e1f9c0cb83c9000e087c74587eb884e53d210fce83000e3a3c10f835506ca0a9c3f58dbb1d0e3a6c20888ca8f0f152429f85370a8a373c13a93ee832f0d541b2821f054e3a3c0038e8301720d6c16b8787032e57aca188f39122a09d44b38e5f0f92061c4c593dd2bc9262e028817692cf384415a8eee922b3ae415a8df6832f1e1c1ad836505ae0d5410f82a703a6065c4bf891501aa267a257ceb91e724f8c76441979d1e3a0c3c3813506b60d9416b83c906aa087c153800703ae07644ce8967032e0fe401984af1e722fbc13a8ebf08223b22257c5490a7e14dc2a284af251e262a4cec1d703b20edc028803292cf3a3c7418787026a0d6c1b282d707920d5410f82a7000e15240eb81d30a7e14dc2a281d9032e00cc4b38f39133a10b44c5c98b1dc9267679c85490a7e14dc2a2928f1c82262e12393ee92cf25ac5ff478786b60d9416b83c9043e3a3c0038e831b9e370c6d88dbf048e04bc15a83b903ae07642578969006512be55280a917fe11e460043c99d1e259c1e4835b06ca259c16b878706aa087c1538e8f000e3a0c4fc899d095e11444c58a8104ea319c054893c93172a0c4c5499d86b60d9416b89f903ae07640288fa10066176c4ce868d2bd52a0e13a8a8188c237da4cec99d1f2225a24fcc1d703b20fec25780511f4200cc2ed868d2bd625fc13a905c92cf0d541b2821f054e3a3c0038e831b761f9c3f58967119610141fd8f3491973ce409a81d3119625aca428e8692d702a45408aad01aa2a8a465cf391195259e79c8051119739ec13a81768fd702e41aa8365043e0a9c9c047e786ca0d6cb10478786aa0d9410f82a701721e062e585d90ce91bce13a8ebe895f118470143c988c236c210fce8f000e3a0c6dd81d903ae084c027803325423a1c29b854508a225cc73f824f1d3653942688e951c5612d4503419787723a2a0bbc1d703b225944b3803281af1a243818742800f0d941ad81d903aa25ac54180071e961bcc7b980d705b204842348e0a81af3a0c4b58197150605dc31386f306ca0d6c12295ef05b9001e5bb8ccd07923a0c0cb896b150605dc05c8479000e035c2288dcf1196283206bcf2700ce117c2308f3d1c06193c310868d05aa12bc770400787922ddc66684791d0625acaf98197150605dc05c854906ca075c1aa853f06b614dc2a281d903aa0edc95082a7270228343c093ef1eb2094c13a89f908c61f9c3f58e070f0e4a4c9988121043e027caf682d9000e085406b803302f6016c71c47818a9214fc29b854503b20754033845f08c23b3c70d825304ea048404f82b30f0128365068dce999b075c0ec961725423aaa5bbc3c91d06065c4b58a8302ee02e41b281d706aa07646b68d8f08a2362c95082a7270233321e4c0b91d06065c4b58a8302ee0f245bb8d7f1de618841098a1319552dde1e48b769de733346c74b779506363c5bb8ccd88be36825bbc35506ca086c1538e830172065c4b58a8302ee17dc32796110ce50f264b58a8315ee0f224fcc1d903aa3c5417b93551c0d0f26741896b2be6065c541817703ae07641e48dcf13f209341298dc316ee36fa506c45f1bc127e674181d703b227e46df92a11d56117c6f088cb88c2232c6d849f980ce02e42fb836506aa086c01d82a7013e1dec93094a71b96117c6f0864f0ce627e46e184610c3e526c6d843c987923a0c506825306aa0d9410d82a717e52836741896b032e2a0c0bb80b90a920d941aa853f0a6e151450682a727de117c9c08ece941b3a0c4b58197150605dc66681d903ae4a845068439184d28360ec81d7254209345068ee49d973cf47658e02999b25ac7418197150605dc66680b89d9742dc7704ccd999a14fc1ad845f08c23b2c32786210e061beca084ecb8a920d9429f835b0a6e15140ec81d505b23bca666c1d903ae2dde9508a0c968f117c79e4a0d88724f5a1e4c0371d0625ac05c8197150605dc2fb826f04ea0f243bc92cd045a152429f85370a8a4fbc0338a0d06560cb472a88691dad28360338f551d72118430f949b1bed27e61db83550a6e0d842a295f125e10f2654183c913eb019c03280631eba3b921e4ce8304ea00dc4b595f3032e2a0c0bb809f013a09341e48ee51d820caca728e63037638e21e4c3b11d06093413a81d703b2117c23083c925423ae47678ecb05aa37da1e4ce8304ea09bc0cb896b150605dc05c93811e7a0f2421dcecf29ca39221e4c03703a62e04064817d02e60f244048a0d0ebd05de0eb81d303b237646cc8f6d1ea200dcaf984070762019c9c38ccd04ea3b2410992a108763cd45bb89f513f2032401980591c8a05dc3bd809f013a09340dd8b471ddd05de930876302ee0f22666cdd91b323db47a895f3270e019c203803703ae074c0ec96251d92084c950843b1e6a2ddc4fc803300b23914666817b030a027436b83c8ac4b4e1c0338407006e07640ea825308be027ca818f950ef616d43c38f8b1c22526c09082d51ddd4e1e0338407006e075c0ec81d508a23cd49508ec904a609d404f877d0fd211849c38e10abef10747bc4a83832e2a0c74d54298d721ca2915c4132bee584a7b7c6b90d45311610a8caa95072a0c4b5853f0a8a4a74195832d09fa56c49154ad395a63cc42098f6895a7105c20e8f2a95072a0c9c8942912d62b4c6c98d6d0772) (ReplayFast.packedGroup 6 0x333630182a5045d2ab66008ccd08d23dca4cec437015d1e760a08147000d00fe01f879d133a01d403c807b00ee395c72d8def1cc6093c715499d8f3a00fc0eb81d5000e012c0588aad1c8a39440dc832f13393916722832b1caa396c12a8e6a955b0a945564e2b9cd62d1c2348e708f3b3ce401f81d703aa394403b81b9065e0cac73d8e2b0f393ce602795909c5714fc2a2899d01ae13e24cec53f0a8a10b427c48fb8a7e14dc2d540d78bee524a01fc03f009a014406b478188c237ca06bce2b1d0e14dc2a284d11d2a12d40de8b24807f0d5429b955701ae00fc05581770f0219c433a82fb2c123e8412288fa8f03075c0ec8780927b0d5429b86770cea17fc394417783ae07642ec85db006500fe03d80792aae00fc0bb88fb9cf61e7673f824b1d3505de5a388ca81af555c01f899d01ae01d403c807b1c8a05dc0cd853f0a8a13eca8095f1048e4f2a0bbcb4700f601d479c40d7933a555c01f819b0a7e151405880ab02ee050406b8e45085a13eca8095f12796091c47d8f0c81af3e840cd836503ae14fc1ad854503b20854196824500660b741dc85d90a064f2c3ce825501ae24f24ced557007e541c058899d042a3e42a83c19b0a7e151403a807900f639145a386fb0a064f2c79c82471dd233346fd4f399e1633346ff4e459e7239127c8c4331f22391678895071db92fd6314868c807f00fc0a78153000e029c03c955706aa14dc97a8bf50bee192438087030b9e1ca4339403f843e066c29f85370a8a02cc05583f9086a10ac02f807500f213eca8084d12be257cc3019591045e0a9401f8f351c8a3d44af78f78807f0834309824f1bfe371c7868f07007e38caaf9c5450a6e134429f819b09f657ccb0096112bde3b141258f78ac233d441258ec0ac033afc1258f34abe739141258e2eab230a64ac855f18a8a14dc268853f033613ec7758ee51dc238c4af7c4e3096a06f459155ed8dae4eaaaf4c8092bcb0acc348823aabc74eb4a2bd4570ef153e690c92c6a9b3015c98154af829e012c057548b83ae076410a808700654bae2fa804925d64b1a82ec2c520b95216124809e95070cac313853f0a8a021c54154578d2208daa08c249083e184ca6553d78b0a07e29c3c0812bd14d5600b8120a66f4fec1e5521f8bc6094431e505d83b2075403f81209e2b5804a6c8f2a9de73c2c7b9933b1dd13b2e7ac8eab9ce23bdc0cb8f7e9c8315841bf871e9c2b4adc6e9d20f074d372e788840d1e0d36fe6668c009adb021ca454ccd88c6319e2308f58988f0cb427e4c459d9e095c7ca4c018a9214fc29b85451c16386c22f8e06927b384449e8f6c97eb3a0c74d824f1cfd2fce0ea8a930a920d9429f835b0a6e151416e8aa5020a37fc7058e1b2bd6117c0438e0697e3397caeb82f696ef4bfc0cc4b47804a009c3108caa8fcb0adc3f2933a950318ac9ad4a0d88962122488c62d1889205637184f8832f06fc27188148173001c7418dbb024e04c46f980751af5001e05c800702ee087c0cb4787809217d450695088f03172c2e680328edf3b3c2348df6843f1804028843107b1065e0cb8177000e3a0c1b28355043e084c10a82a71e7225943b782751c2a08546e1835b2b8636c415a89688edf074c48882131b7e03544b8421f800e1dbc0268035043e3a0c3c08dbb1d0e38ac72f87c9030e4cdc74a4781809e39ea3b7c1d903ae00cc2e580b906ca0d543c08231054d087e74d819782ee001c74180b906ca0d541ad85f7086a192431086271f420b640278c47054e57ac604836506b60b6462582ef193105de05c8197043e1dbc0bb87871ed905de00380b902ee267e301896b809e08c20bbc76f1ba63a0c0cb821f216e382c0938007042a267479580b90c9e14dc1b2835503a61514153899f21ba09540bb8bf3009a25ac5f883c10cea2fd42ff84d6941b49641e54899a8ae397a3b7c007032e08544ce8899141a1dbc20284111e4d1dbe5068197043e19f40038215133a08d43b78f2708c23b2a3b7c1d903ae065c10a876f00663a0c10f90b71b7604d4228815b11a51dbe5068e83113202e40cb8007042a267410f8787216e36ec09a836506aa013c1538a8127ba204c3b78e5f1bee11847604a0d9d06226405c8197000e08544ce821f0f0e36ec09a836503ae0d540ec83b90066013c1538a0d15024f74409876f1cbe39ea540c04f03a61bcc5a3896b17e1283620886f3168e2fe244cc0b9032e001c10a899d043e1e1c85b8e831b760d940eb835503b23cd42288043141a0ee4019804f009a0a9c7648e4504ea17d444c8c67081e3de2506ce11127b11847a847878c5a193c29f835b0bee5854338421f9d1e001c0cb821503ae076410f804f00660ee4465421f9d06001c0cb821f0f0e08544ce80b906ca0d541538b77009a2834319948b05662a0409a8c01127a02a49404c019e6a3afc5a394af2bae397a540cdd91b9610445404b479e6a095475f4a0d941a2d1c228893d0152319c1fd84111ea12d1e5a38f2696ef075c0ec878100651e1e1378aad0f0e267a556c04f2bc527e66ec82751d911e1e29f854513f20f3c3c34aa386562a0e19694f8950336fc6ec8de11b6a095430693e5096a37524fcc3df141a09d422f8ece933f374c13a90dc8de71bcc6e5498b8c4e4faa10fc36506b6065c3138007048a0b7410f88cb9d1e3a2c390c45f1d49))) (q (ReplayFast.packedGroup 6 0x75c0e981d9006a00f401d8bf5180611a44fc807f00660edc3e995f4980715240e9853f0a6e15140ec87d327dd2fd60e981d90fa63b3a4fcc1d303b21f4c6fb4911806a24423b4c14524951bce037836506b60b643798f071e3211a43b48dfe922300ec75e87d3854a03ca3b4c1d51bba051408e46f38de601bc7528065007e074c0ec933b0fca1f4c1379331013e00d407946f380de00fc74f81d303b23b94a668eb9054a0154079406f807e3a7c00380b900be1bcc3b4807f00fa01bc48889f917ea370c7728e57006e184404f8779259a4ea47754bf5807e001c3b4807f00de3a7c379891113f201f45fa80371b8e373c6ba8de12ba6179437a8de497eb001c03e805f017200fc04f87790d2251045fa82b71e0e396c0cb8f0c97eb001c01f807f00fa3b2a4fcc00700be02e47888dd91dde3e5401b962a80df1bcc74f806f122327e44888c031ea101be3b48e9f0c9e001c03e807f0de6017c05c803f1af22fd46e78ee500de398a5fac03f0172001c02f86f30ed201fc03e8e9f0c9e35e46dd8e9f0c9e00fc01b809f0ef21a449668d7f1cae51041598bf51cee4b7c7334d7f8c223a7c327886927523baca2082b317ea3e1a6bccf511bb23bbc73580370c3e21ac04f8f9b0ef257945fa4d759bb236e46e18de9081a21aa39ccd710e7206626b8c53f06b60d842a286a30e461d0a601c3f908324a547934bfb84de0bda5f7c5e707951ce632787390d1527e697a8dcb12223d446e784191e4e57e4b024911881a102c7bc4769807e02e4045815515651bce05c8007011600fc04086f302b22aca379c007010e1da41ad808106ca0b5c02f8017007e3a7c54089670de63bbc75c8edd1b862444770496788464f1a379c00700be1bcc78c8f951d9e378479e8911883253f2379d61725ea001c02f80b912221f4c998809f12ce0aec5f78bfb0de610644fc4bfb9e22106478149118c324cec11d82bb1bfd1da61ad800701020d9404382d700be00fc74f87691502300c4888f191e063b746ff8f111b8e1064a4e4911807e2fec4888e191c2237eca038e02922324443bc93310d2221dc622888529563e52622ceef1dee4e847704c0388464a525fdc3f9252a581c541cc031e69259e70884191c051da600380b90ed2259ca6995f71ed9259e040808700be00fc5418dd91c223bbc4b395e2965f382c7748911056a515a541c081010a021c02f803f150637ec6f78db100df00dc037809e9507021c01f89110ef21a449f18e7e92234eb46dd4769800e02040438085007e3b746ff8f111b8e396c785841f275a01be3bc869100dd1b6677482b51c1500fe74f86d9007e38ac3b486030d9e001c00b82308ed31da478882571d791da612c82531d9100fe01f86cf000e005c2fb82308d9f0154666403f807e244431386cf1afe0cac01f8d790a7e151438086fb09fa36946d4803f1b2a13943818dad0a7e14dc9f587691506364a3b4c3f9085210bc6c78d8b00e221a402493468d9f00fc48886270a9214fc29b85450d9e0cac72a80630e061c0437d84fd1d8a3b4c76b81bf09ca4fac1fc8b2f085210bc9f787691d7d2cbe7628edb0a7e14dc86e8a838b52165c6a946cf84a6140e196870306b614fc59787451e4a3c641958e5b0416189c10a85f706c215147908a830e0218543988f070a063c7435183b109da1a542f986ce965f189c10a925f19551b3e3678a490c961782488cf551dba3af41248d868db33a7c6228bfb0db2394473d82491cfd1b6637d8a830db224447ac803f131635c47bf854920ba14dc29f85451c360fe45fd8e512c2e2cbc0df95d492234c740138910965f01846f08fa9024a52249a946d98df614fc31385450db2021c934832b09f91b6619585450a7e13e45fd835b0cfa1d1c38186d91e9a3d847318f6509ca06fc3988b2e8db341744c583f90e061c042348e211c4a37bc70e87310d2a1b626b8c1d303b20a7c6b881510872015c0794d7183a658225fdc03f0df636a45fd87011b4a1a5429f87031b5a0cac6bc854509fa262c1fc905d1ae2021c5a38d8f1b421cc436c4d719ae2189c93493511b4211a46c74bfb97f60d6c1b086fb066d2fee01f8d831aea00fc6ca81d703aa1beca728da91afe18747c88d8b2a02391402480170372136c5fd4f9183ae074c02d818e9aeb00fc6ca85370a8a35d47c892671afe1c046d284d3096e0c54670526780ba56427c8c03f1b161c04722803f1b2a35d425a8047075e360c10685f71b4a17c496b8809101e223c37d8da90c3a1a549c586b10ec20c5438b864b1f2235fa722c03f1b2a0fe41fe80d71b1d311674f8c45045b180c14c822c988b00fc6228d7a9c5700fc6bd4c45807e3914b008e2b010e3d4403f8c449c5700fc722832b29265804764803b1ef206fc031853f0a8a0cb47cd84fd1c56499c3bc809d07f2102c9568f50a4cf4b349b292671ea138ae01f8e452c02074c0918e2b2bde04946ec9609853e03c294fc601076e3b1421082150a92075c29f85370a8a076402d948b00664fbc04186111caa06fc27193a910324a1494f83dcac03095c73d4e5185325442722ce511c8a3662af9c6f1066d57c60298156988b541c62284692bdf384412b8df6aa0f18b4163935aa92739ac12b8e549f230a643394e519ca23bbc1248ec89ca3094412b8eb89c8b360c1258d7e9c5707640ea82c5022d) (q (ReplayFast.packedGroup 6 0x48c13782a5013e4bac75e891513f1221678588851dd1190e48884cd01ca01bc74f86430ed31da4774806518891da61b2835b15021da416b4c458c263112442ce0b0256579c4424c45807e3a7c1b2835b1502526c16b46439222179c1df84cd01ca0ee4037803f0c863b740328c4500a633347194c45807e075c0e981d9260600cc0798123042609bc9758ebc8c8724f4af5864300c227e4601c12b013d27e63bc93310d2221dca208c448c8737ec32189f580ca229249ec08b01ee492c3218123028a183477480651e29244626680e5077201bc043948b00a624f40918e83025624449258dec922327d409183b92916015404385e7007e04ac32189110c1a21c443b93e525264cc425a8c030142492cafd49f58772522c02a8053010e1fb44fc89f49ac704ac70549f9824600fc0e980f104de27e4030812b199b53cc78649f99bee528c70649f59c6604ac6f6493d80de03941dc948b00aa014c31980870bce00fc74f8ccd13ea38bc9d08e490c9e1fb46f6806125aa4bac727826f25fe24f24fac03f01ca0ee4a45806f00a601542f38ccd099a27d43bd92612526502c40389f9007e3a7c7628f831ac3002c2ff826f014927e61df95fc93eb0ee4a45805300aa179c6668087013e028c03081c12bf61fb4488d3a10c87152429f85370a8a386c3b48f72899b0394037803f0c86133400b805700a6015448889f513f21fb45fa85e70c823336438887724c24a4c99883cd013e028c0318e271807300c6ce4bf59d7e38d42f48f3d0c1a18f443b9331044e57824fcc01700ae27d402a8053077200fc74f8bf51d7e38d470185e900c2027c3bd9331252621dc112863d062a183c3068f411e8a27e479e4bf5802e27d402a805308ee0ee4045803f1d3e074c666815d01e209bc6b0877b26624a4c43b800b27424f84717860f28162fd26b0c09f00c237ca666c81324c21e0c438809f27c20184031860f1bde0cd47104c03830208925facecf1dae3b4c4fcc64f0d3a17fc97849f583aa048c09b812d260237fa488c4cd002e24440918137025a49ba488c06f099a014c321803f1222027c05180652c3638c2488c06f099a01540298057003a190c072803f266221dc48889f500ca50424fad33110ee1dec93083b9007e3a7c7708c451c62193c315940b27c23bec30785ff1dfe1a742f049119d7e3ae4386c5e729dd133607283b92916190c037803f03a60764079930304de048c266800b0f924cc404f86f380ca39fa266d30302463a7c0ec81d301e60a941dc948b007e3af475c8065013e1de43488885099a5102321c0e5077201bc01f8e9f03a6076401a803b1222522c09b80f304de0a9475c864325ce13364fc82b3270d12be6668ebe81cb01bc0458e9f0de62fd40728035007a00ec01c8c03095e11dc0e981d901e60a946b08ebe895f00fc74f81d303b235fc07982a51d7e38bc30083dd099a3b1494f8ed3095e4b8444340e583a60764072870d024603b2386c9f501ca00fc74f81d303b2358c033809f0ef64a4c079870d04de002c6bf470d807e019c04f87790d221dec94992611d3e193c06381d30a6e15140ec80f304de0a94005870d095e3afc10a862d076e18041ee8671253e4ad42694d63807e3a7c0e981d91e964c0c0a280f31c0e09bc15280611d82027c3e1800a93eb039401f813713ea04dc063803f1d3e15240e9853f0a6e15140ec92612526358c74380f304de0a94005870d27dd358e23b808b1d3e358621f889c81cb3a7c3278d6100aa014c00b803f04de03946b19293001639ea6b1cd6303ae07543bd8817013e02840958e8b0c220f9c26d924b037237b40dd8dee9ac707640ea806700ca01847728e0705aa045a6b0c05500a6015c063803f03a603c40918d6113eb1dec4fa809e9ac300fc74f92931ac238d475f85e9044a19d418a85ff1e813586930870d1c72201c7a6470d8bce0ebc01f81cb00ce184404f877926624b3443b83e71b0e1c2c3868d6304161d825fac03f1d3e074c0ec8f0700ce2fd4488809f0ef64cc494988771ac203cc9b693189ac300fc74f826f054a002c75e491183a607644884bf580ce074c0ec812317ea00d40764bf58246074c0ec80ed024618446b280c7007e072c0e9805700aa4db47818ebd01e209bc00587c10f924b340c383e7079611142bd847d29751bce03786f302462fd47838f1900ce4c0c01a86111aca031c01f81cb03a6015c02a8f031d7a117c078826f00161f043e492cd030e0f9c233846529752fd609185490a7e14dc2a2812b026e2fd46b08e1b2606005c9254d618c2200fc0e98d61260603c401a805700aa09bc75f85e928c535863088067018e00fc0e581d5007a4e84438886f24c24b341f3846708ca4c0ca5d8017260235825fac03f03a63d6498194d901e200d402a8f2704de3b049d0929700151bce037803f0de608546ba8bf51eb218346b593a110ee4cc404f80631eb935ae01f8e9f03ae076479383b700ae00cc601805f29952fd601f8e9f03a607640338611013e1dec3bc933124c24a4c966887707ce360c6b58bf50016362e13780f29b0f15ec30885e7290e361c1e54d6b9ad615ec30880c7007e072c02b80551e7a3b3c2f394a7290e361e22294b09b0700fc74f846908be4e84a668d7f00ae0154afa4d7f83a607644fc80ed01e605146bcc2a521b935d610a803f1d3e) (ReplayFast.packedGroup 6 0x72e74787811d1505de0a7930281cb01242fa92c680df3a7c0728177039601bc93e84cd15ed02e698180b8839701bc0bb81cb000e021431283f90a7e151437d84fd07dd072e072817707f201bc1b081cb00be4a3a1b0c1232605072e0bb83f91d3e227403781cb292a2b4a0e5ce9f07720394a45806f06ca0d6c16b83e702ee0fe474f889d07720394a458e83007e074c0ec80f304de3a1c20b8eeb0fca3dfa0bbce8301ca3a7c037836506b605dc0e583b9291610a4a4a82d7150257ac64f417782ee072e0e58e8a82ef0d8474180e500de00fc74f83b929164da421d81772496048c3798e8703b2074c01e809f0efa1fa49c382b317f603ca0bbc3b901ca522c0bb806500c237ea0bbc35b07720394a45836505ae3a0c0ec81d7087600cc109817706c201bc74f93690c4a00fc34683ce88770d840378e9f26d20ee4072948b1d0600fc1b2835b00be020416b83e70d9e0f3a1f3c62526b50f3e2de83cf03a607647678f3d1b164baa1e7c1d303b2362c3f28eb925d63b821b0c43b007e039474181cb000e02e41e7805f004a009c74f806f0bee373c01b809f0ef21a441b0807f1dca4cec7ac864f0c420f9a1b0c3611b7d10ee003806f011618940408159000e009401380b9007e3a7c6558bf2879f017c0138f4b2916020459741cb80de072c01b8039079e585ca728db4879f072c01d83cf1cf50f9e3448671095e17821e7ce9f01ca074c0ec87d28397019c072806f007e3a7c0e981d9087615240e584cd26060514079812304de0a943b792eb1109072e2a4843b07be3a0c072803f079e2ab474f86cf042a031c0eb81d903aa01fc980803302460edc3908067007e027c3bc92cd0ef649840e58f731ad23cac86e8617294e17d41f3844508ce52c21e7c06706ca0d6c0ea82d9079e0474091809f0ef21a4439c43cf87be30046df83cf1dd1152674f806f0bee193c2a486708b7b04dc6b1454980de188474f864f0876019c07285f7007e0d940e9835b03b215249818123013e1de4348868d056654142de82d725e203cc1db8067007e3a7c072843b2606048c13782a51d0e4bac73d45bd85aa39fa2a4c6210c9e17742ef869c895f193c1aa8537095d10ee74f806f01ca10ec1b0c007004a17dc31080270c9e17841b085450a921a8c35c823125ea19ca2a4c0250bee188401393668877019c01f80b9013e1de4348877b000e0ec4741806f0a9214fc29b85450fce1da404187ed0b6a16f430b8de11c3639c4a8180b70ec6058421d47ed80ce027c3bc92cd07ce1fb473884e31efd1fb62348def09c638323f3c0670172027c3bc92cd0d22001c03f807d0fce0f9c3f6933b1cae138c77547ed800e01fc03e8eaa8fcf185c30f8ef68ed30f7cb1495eb2a091ce6752933b1cfd140e1e59259258d133621793c681cb005c003805701ca3c0c6b38017000e039402a8ebd00de3a7c28180e50e723c1c00b800700ae3c0c02a8ebd0bea014c719803500de00fc74f84cd1dba3c2c03287691e32527c6ff924b0246027c3bd926129d23c323b4c625003a007c2fb864f0ed11ce600b800701ca015475e801d003e3a7c03785f70a061fb478c87e71ee9039600b806f06ca0d6c43686270e720394b0c4885abfe3cf2072c017000e039439c888503aa4c02442c14511951ce6037886d0c4e007c74f85f70c9e1ce4978486d90da039400e801f1d3e01bc2fb87ed002e3b9477b87e72c4d21b60728017000e015c037803f1d3e08d4032927d10da1f9caf588850ef21a4499d823b0c3e3d62442c035013e04ac6f9486d803a007c2fb87ed8c9e18843b4c5e10e7319c4327801d003e1a761aa85370d1212be5bb8d70879f019411a812b013e1de4348933b18ce3bca072c017000e01bc74f80e5099a0194312805500a6015c01a801d002e007c74f85f7007e2b4c1e784af1c5e38f409b809f25d61de4137869126764e0472444af80ae2b4c0328055006a00fc74f869d0ef61de4930869126761ce409b84af29d23b147bf92eb04de4e02257c055007e3a7c2da85f504763b3c15984ae8e734374a5c8f688d3b027c9d581371ed112be00e801f0bee0d5429b864f0bc21a2c39c8670879f2b4c032803f1d3e38d475f8f2b1e6212bc09b93ab2726539c3bc8f3d1e821a4432785e10d3a3d1430e886d2936380a072c3cf01c9190e3218a7102fa2a12321c185030229aa1e7c545002e14fc1e740e581ca01bc00b800700aa014c02b8035007e3a7c7708e311d7217d42668ee9026e588c3bd926128de3baa266c62508524faa257c1c11e61039600b939100df3a7c03780e507f22274b0380e500de3a7c1fc889d1505039674d806f1d3e074c0ec80e5099a190c01a803d007612bc07989151af1190e26680e500de3a7c321888512221da44428e9f077200fca4587ed00ae014c02a8e031e0638d475f806102563cc404f81c10ef6539c9498d611e81244603780e5099a190c44283b9007e2444a45805700a601547818bf5024604ac9258e02922301bc07284cd0c86221401f8e9f03ae076448892a1122a43747b98f0b1dd217a44fa49119dc224f40328f031c0604ac488809e922b1804a5e49119e0657ac4fc48859d3e00fc00b805f010e020498188850246259c04f8ee129da380a321c0e500de00fc74f836503a60d6c0ec83bf1222190c00b805f01020b5c540930301e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3fb60be81e09fbf01d403c82d69f5312448814fa18e1e1f4c07a85910c523c527cdcfed232209248ba4f959fb2092c7ef468b8c5a1a2a7c8c58f0366081a7c3c37f0ef93e0e1bf92229eff03d437c8e249de70e542c28ef32b293dd61238fbe9ee7080c03e92129ecb02ac7ae804d03d13d8687590490576442a7aec04b01553d663de88bd13e93d561bf952524453d461fc863e9e9b1b943e94f4b86ea0e3c3a68f4587521fec45a8f069e831574229871e9e7b1d849fb4f35a5ee1ad2795c3750e393c9e37887469e4b4ec40ee4f218eaa1b9499287289e3b03fc7694eb99d721df278cd2e90ef93c569128198922b31fc48a8d4c971315a45c44f11819e1e3a786c359055d2e261b98b890efa24546384f0b86e61df2783c5812a893c0e02b84d0917f383445f4eff87523bee3fd920d1c4d3bde1c68e269de7482c0fb4eef8f560bcc775c7fd07513ba6aca927b27ad3b9691e87809dc31c54133836a9a6b161469a47758eea04f276ec075015d3b6e75c92229daf0e8407b94129da748bc3dd4ecf8ac21c7a764c39103f139c62b0837f1d92078208ac1151ce13b2eac095211c313b2691e921c9d8b45ac3ed87ae9d83484c05e8e3c9d7f020c1224ebda4ba19aa75cd22d07513aae90781f89c3315743338e189d4b1efc24c879c9d1f4a9c741c7fb1cff483495b4e7b8b8a4dda73bc35f06a60d947314e71822600ca3d2c7a5100537a65278a4b0bc11fe637193be8fc74adc1c887e28fbb0b9c12e837d0aba199c0688de90fba1fe470847758eea200a735d13521ba092c8784e67a08e411412590529ccb015c2204e5583da39540f74e63a47250dc1b54e5b80aa51d272bc0810879395602980ee9c9f07bc0f680532619392691683aa90cb0bcc4324d3581fa07e25c4cb890efa34d2722c7f30f8938f6101921300fa046a71cd20f074538d602b83dc9c6704cc7eb4e318a124292717c441279210da715c305221d389e07f858303f138962c883a10e8d388634385e09c3b0bd461e4e1b85da4a9a537c56b14dd38660688e1188fa55f26f4c6671bd1383640283a69c1748740b88e078d4a135244dc38d03f121961ba9581113622cc1a288649c07099c32c4dff8f7e1e726fdc05528b937de119822f009e1102353c6a710cd37be15582af04c60c0a374c6df0dd217826f4c0d10509379606892089bc3094ca814ddd808a539a6ecc61328e51476384851c94d715ac535473987fe1ce236cc0450db116f621085bc9bab184c90f4dcf83a657026e5c37b2b99260e02089829b8f0954a7e4dc3882a53ca6dfc04928d936e631993b69b6b1844a434db188224cfa6d6c41127cd36a6035949c9b4b1834a104da18bca4b520ecc5f303b13676176961c9b1f00ec91543c986f20f226c5c47b2b69361e2c095ae9b0715fcae842278072089a17cc12705f135fe1c195549af30ddcaa14009806e00226bac255253135c62fd94a480e301c4a334d6b8296511a6b4c065297d359e02093ec9acb0124a324d63808e51ba385c05726811a6e035940483a31c2c34d40bb83a202ea556c37b155927d62c289f48f030dfc3c04d6180fe53022a4c07b0a91333602494a6995701cca824c678ab255da622c41726b13016023940a980301dc98a4bfb86fa561a5fac3812a392fce2b2956496ef0154a354b47849e4f8a075c05301d521a6038886890ab075442a45038c0a140a597c56d2b452bde219940295a7021c956423380ba08ca558c395241a22d42c289f503ee1b240cd84fc955b157cae74aa58abe4ec4ae74a858b1616b2541d295113a0a9a538c1ef2b7a03ba537c1ed03de02f49364a6b8d9e180c11889f9831a07c24fac3950e6525a62ac817d06fe078249ec58907361d0a48ac55b2b511df62af877c922346cc0df90bc91971d3c2bb859c910b15cc2aa859c90db375c6ea854a8fdb15fc0d181f68fcf142c29047d38b220e843a1479d888a155c29647818ac2078a3bec0cf03c51dbe2c187430e7e0e2433e921703f11b6e37086da8ed30e849f847638bfe576239cc03d0bce480c30885e7263200f4438886f24c24b341e685092bb51a0e32686828e43160c93c81f48de700ec2f492028db312dc18a81888da7014c0f3935f0da51a7603294408b7b179c40893588a9310aca574545a4c2510a281c05b286512be219938e88cf01242fa83cc87cf18ac34443619b7604946f941d9862a08920e5c017250105de9dd823a817301f4090406f8bce1054452403f80de35ec05c803f00ea1e7201fce9f039605dc03d81d91d3e072c0bb807b007e3d347068f31043e11847b4403f9d3e072c0bb807900ee01ec01f821f087500fe29f854509f60d6c1b282d7007e0f9c7a583611cca138c60243e79d3e100c20d8e071ea22d1c2318f5882ef0fe41f380071f4205dc44e928108ce3d347a5840f1e4d119e2338f3108063caa233c3fd07f63da221dce8703b33a541fe8e8a839702e41f3803f0876001c0bb83e703ae076423380330772072a233c35b042a570c4b48e7f1be60ad4741443b86ca14fc1ad854503aa01ec053807900ee0b5c27d8bff281210ea05cc3e701724c0c00340b987ce00fc29f854500f601e403a807709f602e41ad836505ae07545528a6f15262ac40d1843b9cb6395c15a8dee879f17d41e743e7802e012c00343cf8092140a1b0c6d91e15) (q (ReplayFast.packedGroup 6 0xfc32d8355055953ee12894faa9ff0944a7f47cd80e61f32a5bc049296d13ae1ca84eaa5cb01f4972479b875e1e6a552c37b1549586e1b9961aac4f1bac27c56259fe21044802562386f6078ab10c38906d5318e1bd8c62ac3b008400b80f2ac3745c40f156198aee15e42b98be4ac2f18141ee523da47a5602b0ac38d0fd958460419314ac1b0e349674ec981fa3b22af2c08507e9573e31985e0ab6b15e43d487ab241a21640fc812f0b3d546ea8d95b51f6604c48084a73abca29ca9c3d3872b9e3ecc09b904ea32f095c1249196ac131394699426d84da1962b03c71f11520e3c77556058aee4a22affc5c507e955beab788bca4af495c1d555fd8052006c07755fb88aa4082af5c2132bd557de2b6872cabeb0e3c28e4c6386fe318a8e4cfc3220e09448754acf88324722539cacf14e557be1b981e2abd7085c15455e78aa2153c67b522f86ea48baaf2c5150a1e29d2538c56d249202f453855e38bf60f6aaf0d5e11622142c68155e18a22141458955db8aa2153c50355d586f60bbc5524b3b819e2ceaae9c39117f957461c683a8ab9f4e1c095812f1f912e0e2a985550aa22e0a08bc019002e045a27bce25074213dc10155cda3ae47b42068ffeab8744fc3089124ab8318041ea4e358c0238d2adac12b024e3ebaad1d5a32b6a40840928fc8ab6b04a40968faeab5f01ec02780aeab531ed40fb55a3a09e40440998fb2a70f41249c39102851315e414481f6a2fb03440668b40a2d30e347554fdba2fa3f6c12582571fc53f6e7ed825122d145f68be90050492466aac8c5530aa22f72ac6c5530aa233faac3c07b02b955f615c82b521f155be411859ea2df0dd4ab75035a06a09fc8b755778af20e34ab2c59f0f6a07e2aaac0bd009603baaa2c24f195534e62a985510a9e34e2488c9111fd12b3e2888ace8eeb1dd41d555438ae613ba774c8b5241a098c17d83971dd14efe2b58bf4a6db008c9b646bb8d764efaaa0caad245a4a5aa19c5692865529e2ff8674a7c306149f093ec9d9f0dfc3d588a90f023b3c06394a6a54f1a943944feb89422ac2141c2831fd6344c5f392a719d554de05087c3258d54962b581eeaa4301f40dc551d8c0e1b1a141cf4d05054a661d081d30e220e1491c9298a53f01d494f8118aa37406c7e181252091541600c80170231540e02780aaaa0351fc303960ca9b30864017802503720cdaa60c66f0d7e1c9aa09c581020253629a8c569099d4c4691092d285070a0c6ad52a786de0e349a84283850633aa4fcc56b070203a44fc42838506530270ec56129950a0e1418d131c3a0e3c1b7872b070651ac6a683a30ffa1eac9f68b951afe4c42715c24b200134d61c98d349713163c99c428399d64a9c14181231c552456a808c3c8507344c1b7838f254e1cac61e8c7f043a0e8c3fe87ab0fb21fbc1418b2f2b0a1a9432d831906964dda141cc7f172a24540668b890d82504c1415501843a31faa7ec0c72491497e92f81f6a9e7087486b431b86de0c6aa76c3750e3d1a8631786a0a9cf0604acc54d98d02519aa69c019005206521a6d1852b7a0652140c8a90e361f641a683130501533691f8846a67f356499f8c7ea99739246bc5311824612449889102a983048c248931122793c6678c8e26a8530e0ca1454bf87060daaa5dc6030ce1494e1bb925327d952e60158025022d3e861d0871103aa48e47d09262a9631b8c99c54ab8dca1d1a7d0c66d1f41529e32d82aaa94b0ddc0bd93e11af1528e029818ea9370e34a4d549d872a3beaa4dcefb074d524e1cb9240a5ef0e3c97b548b89a2134c36183d8a91317542ed8688a90f00a400d80eca8eb00a4076540ba41a22d477452458d5e15640c092449d730dcc75c5223a44648740b8940aa8e74fb491e8c66a8df0dfc45f546da2e235e2a35c5692a6d519e222847d08e15196a328d5aa4a7061492954658d0232d2a31c1a3038951762489020a8af03fc6c1544781ea0b34a0a54418abe3842793c39b1e4d50de31285e0a8671b0439254138cb61c92a08c7551e99487e1cc921ea8171a94908527ba4f61eb20c1c17503061db2a04c3951c4d501e187836aa80b0154a30540386224fde35d84a29eab05ec7aa53f18bfa0aaa9f7c6c30d7638829f6c3770ab606140f04ee9872a3ba29f1c04d031d4f863d693d78fe20c5a929d25306354f2600d802301554efe36185e0a76f0ab4154939380aa51fa9c8c02b003a03b29c5c3bd076e133a9c3c12d1f854dde1b882809c431a14710536d802e06429b4c021002e03ba9b3c585072a07da9afc39527ad4d4677d83a2a68f369c38c8d9ea67f199c6a152ff8cfa03dc16d52f7917e1cd297ac217042a0b62970c6030ce5202e38a880aa5bf173c33952ad836206ac01952a7987a0bc463f4915922a2e52950cfcd1f82092c7df529f803202aa94cc56d03a656147d0864f01e94a5e1b883a8a4fb1ee493dc3f1038949e61cd958ca4df19dc8845267838a05c48c2525f8f720fc40e1452b8a260f0425d852b08ad49760268190a4b30e3c1d4522f871e1d341d4522ba4424872666c44f1999487e2c781b5040d48262a1853509a146ce6bf910ea31f16449125171a45a0e9a8b5c1010275459ea8d81c89fdb156c7f64feb9c3a344a7cacf9522e2463c7f54f959f2a094412b9166a17b1604aa048738fe621ca82ec55b06e6) (ReplayFast.packedGroup 6 0x2114b538dfc908b093c74248439cc23b8ca2d824f02a63c1240cc62d0a8614d42678819108612cc25b8e61256238da421d6b1103214f41ef862d0a8613e429a84cf009e0234a3d8e7909c2347c38288431cc25a8ca2d484389c251ec79188451086498496692d700024d4a791c53d07be150c27c947b2cc25aba73cce791e02516c12781531e455986387871100ee39e427085170e0a16543ae48198a7a0f7c316854309f2184429a84cf011a51ec27193a910324a1442996610966347c28b96b30b2a029c24856b18c5a18442a18535099e0234a3d8079065a5ac49d4881910a65acc25996619e8e1a54b3056b389c614f41ef854309f25abe027947b2d5d5ac629e83df0c5a150c29a84cf065a13e403c804f011a51ec1958e791cc2138425996af9a3e1c1405596a38e1e1c44245875c9f1f3974b428e6e8c5b18b404683df1ef63e2430886f51f0a150c29a84cf1e663dec2f3947b0df23e3cb518e432d53204460256a3a8f61c3c79e95130c063df438c8d2f087a4d1cb4a4c0d985e30a43578c0cad2b013c9acd3c9032939a6a3d86389143179c34a863910e24984445935d079a0f1c35896951b3d1b2e4388da48c5b02347bd86cb0c5a3e02345c7150e220b1c345462d8c3651ec38a87110d1e1a24159862d1cd221bc4508ee30bce18e2450c61b28f6228431c85e70bc65a8a734d47b259a21a43488eed2a8a1a746cb804f1cd23c3c0a9945a9e7b016411846cba6b21b2433e808d07be1b2c31a861b28f63ccc2f3863910de4b344348f3ca6b302347bd4fad82a602ca7a4c2511df91b2e30d86c9011a0f7c1d8947b0a7a150c7bd8f3309f2179c36586030c0e3df47c2864d0d2a18e4438886f10ce4b3410688691dda3cf61958e688d97179ca3d87150e261c3c38882130bc21b2c462c6711ef91b2e32688c514c628fc3658f3c9c973e9ca708e4a811b02342fe87150e26084c32285e1003e51826face4729c23e92510cf491f1e4d647d6408d891e17f49c68ea906ce37d40a585fd271a0d74046862705b22884a3d96a8ad571a0469856a99d0a3a0415b962b17fe09347404df58bfa4e3475484691be928862fe96a928ee28829a3c36706ae5aaa510c7011b4e36342fe87150e2614d43878543042628846d586230dee17846d784cf1b2e4d1c2598a2e9443369c6c685fd07be51ec38a87130a7a14d42a182130d92133c6cb84f90966138468f8a212d5b19142f056a98e2a1c3c338547bad5251ec7468d7d08163a62b49d6931b215a062069680ad5351ec027946129c65aa4b3e8f52ad57053c0a982acad5351eca71804f28c25aa41ff8e9cad5359f479b56a788d23be2b41d4af02920312a3dc3f928f65a0c02796a580f602c2b48c2b7181151eeb52943728f65a4479b56a5a8f60fe421092951e655a8e79d96851e095a0ea3d96911b1951eeb41841928f60fe420a84111b2e084c38987150772178431595cf009e56bc117826f02463dac7c0814902a6383c7878eed0fcb093c03587e4a8f75a0c20a841907f251ec03d8d96ad0750dc1fc96831b3601eca3d94372d0625ae4b58d9aa86f084c2fe9436ad4318cc043969f88824a02b4ec03d2855573e38a87130772573ab4dd261188a3df2353c87b0d4e19a2b4cc4cf2d2f12cc69056958cba000c43356938812365aa8eceed0772106438a854706d214f429a82132a3a3c0435086071dfa5064622551d8832179c01e87130e1e4b54438926126ba4b5c255951d1df94d762f3841926b95a461fc9294acf71c54388967aa49b179c389870f0c0e1b1c25583cd249a53ba9cbc63d272e593aa1bc7150e260ee4a1b568f80aa0a5cb46c143261900de01b8133013d5036309940c95f700dc2f18afaad1711541e556858e2a1c3cb4256898e2a5a1e38883e6ad0b0a6497054c988325322b41c4171ef55a062108f4eacff3dec2068d969bb301ac6ec567dacfa0ffc2048f32acfb3d3c20a8f28acf718ac34956798bd612cc22783c6acef0acc34956759f464e8479d56738c22184c77356719d023a145a38df4acdf3bb47878b471c1d59b62f385e51e854cde22785ed266e122290cc61f048e1a6c90c80e4acd709dc963566990f22d1ab33c06b049e0ad40bb503184ee40c2b32c74f2af1598e56f866715a9314e2f38c52acc3138430d86d48cd7193413f866aacbf2ae455982ef159905de3098176a1ab4a8412b825121a957c602695f0acbb05f493d8fecacb70e342bc9288acb303fc23f9576aa6f09dc1299536acaf13542509655099e14bcaa9565580ee4e12b29c123091d4e7601b824d2739521601d9484aca306fc271851aac9f0194126809e9cb70a5c72d564d886a192297cc61f25f1357e22a80431abe4e22b25d27105ad59262828884aadf15dcab79578ac8f1d3c6794915922a33aa2a0c563099d121e2a08533099d12062438ad109022b52243c487090a3472b22c079048949562599254ac87158ca9f564183be58fe92d859aa76b153c2b99599276a166ab1ec75b165d58ee2b19210a733572c338871527314ba67c192e903ed58e66bc92e90fd958de7068862ac6b0e7c3a056338c4a0fbab18c645086d58be2aa8a8cac5b041490b48ad98ce1abc456562b80fe4aba379c2570de536b61278dac98c70dcc63154c187065302783c3931e0d076602281d8ab7f0ddcadf562986ca))) (q (ReplayFast.packedGroup 6 0x3a12606ce91133a3034027807b085602c2606ce91133a183435085e328f630346c682590c7a21bc3488c0f15463b8a607c2b70d392a8e29e85430c66021c5514c0d9d22183435085e30cb651ec6af8c0d1ade4e4c6d38811075e1834a3d8d9709664b5c45080011b5622941968d84981b51ec2f18d5f05c6183432d8259274221c49308c0d27263abc2de8e98981b51ec1b38357055a547c6f38c052a2636da5ffc2b3056e35b46c2499d811a3a32421c08d1e5251ec29a8543016a3d7c6028e3b099e210a350c08d0d422bec7ab496b8dae593a350d47b0e2a1c4c10983b9286e1a8479b8f930d9e180cb428ddb2b9e178478980431de2182c3158f97056e25ac4b9c24d02620194a4c964e8d431c5438883e70d425a1479d8fa30c1a23146cf803d12e63ceca3d8f7d12ea3e94a7093bd1c8d25d6a0792d692e75a144628d9f007a51ec38a87130426094477a8633065654041968e6f1f4a45647be84e52875231621581532b5d1a8610986a1118a573c3019271085638a2462ce851147093c74046a18d4251ec1b3835d04263cec79f8f050c06573c77182d9056e228c5ff806508563632350c3b928f61c542a383690a7a14d410988c52cea4e8436786031bc6573c35080431df23eac9268da11f4d2316438926128f623147d186cf1bc6010c7c0880725ae392a462c87124c251ec3068c2d08562bec7be8d9f100e16f46fa48458e2a1c3c970468b90223962046c68b011a3a4239ccebd1cb11a2e38a8711118a582c39c8845089e11443458f930d9e376a345c975118a1ce4422845112e61a2c3678c0c8d1723144ba8739108a114434549758e72211422784512d0a377cb478d22908b02341ef947b10891a2e345897308c21844a3d8e1712de0cb41958e231be2509443449738d1602341ef90b712e601544ce8edf04b225d46c2499d80aa1a2c04683df04a2093c6c4897580ea05044ce49739b92093c6e2496f9c2638041278dfc918b117c39c947b0e2a1c4c1098afb1f46113c4628f970bfa284cb568d1c918b1ce422f808d15f63e8c22783df28f618dc422c4371a391ce60468f2d108a1ce479b85fd04261c4c38a86210bc2007c1184739811a3cb4345845f08c23cfc70290b71dc609441278d8d1e0a013c44446938d263cfa345d47b185a36cc345808d28f6084c2fe87391e5a1c54389896f0bc21884422c45f1e7d1ce62fe87150e26084c4be96ac8d1751ec38a871304261a2c42285fd0e72113c4b98c268e73211439c808d0e0205c429a854309ae3ddc25c8c36908b02341ef947b086e30b2345c08d0e2a1c3c34594bb1ee11a2e39c8171011a0f7ca3d87150e26084c90488450c0e231425a8c2912ea1a2a462c7150e1e23125a7cf7d0d9e21b2422c73902e2482404683df28f6211472e84b9185210dc57d8e3e908b05c41ab8535018e11440f88c31169e061460747398a6a150c42294e1099e1ce272ecfa50d9e379a4b9c9732d591ce639c8e5d108939861ab85352d2a064c0a681ee9cbb0234a708f771ed612cc61b4e5980865a2a57dc7150e1e52ea39cc84529c21c543878afb089e1ce42fe86711c7f17f438a871304263e9471f85e10c42117c7d14e3f92ea12cc7be4e37813e5a6c3bd4739889e1ce26d9c08d07be10da691c4611c2d30362308db28e73538404683df28f61c3c79e86030e723e9257dc08d12e651ec61383df0e2a1c4c10984370bfa5ab2422c08d07be51ec71f8845184e48246188e43087212cc05a8e4c908b113c22888199c8e1b3c6db4739886e3032345d6310bc10236389870f1b5e0232316c6811881023640c86110d1618b404683df28f614d43878543099e59b439c8f430c7e21bc34892cd2752398457d84b71c6e211421e8c0c95f7150c29a84cf28f630a421e804f0656516c0a481532ce11ce640c868b0c5a1ce42a18535099e1844a3d8afb096612d46d38e4d108a4af473a886f259a4ea257dc5430a6a133c3458c369033023474e468b8e261c3c6d7808d0d163cdc40c8d9b0c5a0f7c21e947b0a6a1c3c2a184cf1f3212cc6228d231012203c966928526ca59447ce8e6d066a3bc41268f130df25a147cf87191f251a2e30888190c5a51ec57d8d8d04a209647718f050d165a1479f8f3b1b4a21bc966936527523d1c19a8e6095f71c4c3878afb1b5f181ca7092090d8d2bee31688190c22179ca3d8afb0c065a1479e8daf1b4e5aa46bb4daf84b216f478f4afb8c5a150c29a84cf011a20641ef843d0c220ec4a3d8afb1b5e369c12c8f1e9b5f38a438784b31a461c642de8daf0df222846d54e299b3e096478b4afb8c5a184440c8afb1f4a16f46cf4afb8c5a150c29a84cf011a20641ef843d15f638a47a48da69c5351ecb4b4afb8c5a150c29a84cf011a0f7c21e947b0d162becb4b8da695f751ec7148fa71b4a21c49308afb08d2379c6b08e1e9c5318442de4819816a023440c8e9c908b01dc02783570a6a540c95d814f03dd206631685430a6a133c027947b0c2259b440c8f43108a4ea473a832b28b63bf40a9824f1e3d2116a3d881724c2358c72688439e7a5a5430193472a252066b3686110c5a51ec40c93432751206640c96b10a8614d4267804f0c5a51ec38a87111086211472c824f1f1e39740a996951c52201c93088711b4a490c7394845809e0d9c1ae871128b605240a982d70d1e) (q (ReplayFast.packedGroup 6 0x113c09b896b07950236037899d286e000c04584d728f6084c0468f371de200f42f6844f041a0f2c4048da11f321a847cb86930c3208ba350c3b90e2a1c4c388862b247e1782349ce1308c63e5a117cf370bda0ebc23b8081045e3e5c32687610d2a3e74317969e845f0b34b3d408d80de000c26b947b0e2a1c442f1808d1dc609446ea8aa310de0acc348822f08a637346fd968f0b8a38146b48692845f2674a1b80030116135c23b947b0882309a046c4d700de000ca3d844f2d3a49844388dd51b421c62037c99d286e0ee400184d728f61c543898213011a2bec79d8f93007a11442f38ddf045e3e8c31585e10c0e3e940378ef50c26094403285bd1e2e5a3c70b812d24c916f61288613026e4e5a037cafb04261c4c38a899d077208bc7d1862b0bc2181c7d280031e7600f426b947b010e4c7485b806f1e2e385c09b80611c6d08be57d8f3b133a50dc7c98003042618341178ef52b9e181c7d285bd1ef908be57d84d7011a3cec2288ddf133a50dc7c985e7000600f4a3d825100ca527c4528e172d1e3c5a046c00301162674a1b84d708ee11044ce9437000651ec613806f2d0a3e4c12892711de901be037899d286e000c1098f131e2e094430195cf1dbd01be4ce94370006096457d8f9280070234001943728ee3642001c08d1d1a000c117806f15f6367a037c06f15f61c54b438fa280df135ca3d821300de3cec36786032d0a21146e695cf1e0a09bc771824f026a0adc973406f8c1a135ca3d85e70c7221c493093dd0d42201c0378e5d29c22062350c5470a7a14d42a18b4e80df51ec30684d70bce18e4438926127ba01ec027821325ae000435086cf0c065a14ae78dc900de3712350cddf0e72118c70b422f80060ee426b947b0e2a0d9c389835d0a6a150c1098f931e6e1b3c30196851bb6573c2f08f1308a23bc43158f9705b20adc64e83e91ef6328c58085091b42133c6504003800608bc74e8e890d4201ec31992690a7a150c1958c468d43135c22783b928f61c5438985350a86084c35088430c56178430388730d963bf2439c61310e6093c78f8f0f0d4f1a9cb3c48738c2618ac2f187150e2218f4438926128560004b3b817690873be478d824f18691a8675484d7089e178c1dc87150e26084c31585e10c0e1a8438ccefd0a6a150c365c4cf0e323bb2350c61304261c4c38a83b90c56178430384d728f61a8440892c28d4351ec0238043102251ec1e384ab0d4212cc6f38e4d029a5a52350ce611c8508be00183b909ae51ec38a87130426366c6d18d8d0c5617843038da7045e508443892612cf2365a117cd9b0c26183c6c2832d1b55000e26b947b0006366c6c6860d045e36243508d6f0d4e4f72350c4d72d1e118c6b9422f89ae000c6c6844f075e366c306867d0cb651ec1b3835d0e1e0b8c5ff8ca51a8a0b641968da11b56369c45086af19b5000e26b947b009e01ec35085e3000608bc2278d5f10861ce44398dd70c0e1b2c6f34843986a0b8c33e836706ba0b746b68ca5057225ba117c2e30bc601ec33e836706ba08bc39c82dd1c0a35b4b338ee28e730504055422f85c6196c1b38357055a3734229827918e5000e03d804f09ae08bc3038843000602ac0a384631c09000ea3d84d7045e181c42186a10c1a1ce4a3d84d700061b2c2a18535099e49844038e611c991b2e36596788007135c227860d0bc651ec7c28003078e1a9e93087388007113c1d7860d0bc61934a3d8da510e2498435380032855210e29a85431e0a3c7c22788431e1d08be350804f09ae19f41ae87110426573c1178873052e3c14920844f1a8e1a046524873809e08bc13785e309ae51ec43d8dcd08a63694439937090f7013c117826f0c1a178c26b947b089e4dc443d873990e25082350c04f09ae1934a3d8f370bda113c3508f13144208bc6fd826f0e72376a510c6071f32135c79b844f0a6a150c4218f7a8d433cdc29a85431ef61a843038f991087133c38cc4b31a6d1a86a3d84d708ee3474171867d06ba084cae78df71de2490415b8ca489af210c74886a1011a51ec38a87130a6a1c3c2a1821314423ca47a983af0bda17f4a728da11c76135c7af8c050972202460685e1145e1c643818f66981b182c31086230c4e3d6c7b18ee70c9a1a541068760944350dc74e8843811a28844218f292d123cfa421ca211d2230344218c292d12368a614c42b278a3aa2421c6a10bc60234a3d8d911086498443886390c1e59cc1968f62981b18dc046947b011630346d08f5f0a6a150c7a7843d2d3130365108da12d123e9c6148ef90c263032614c32d1f56183c606c5bd1f012a8e128806502ed28867488c0d133a30a430686a10bc651ec691887110de49843488e85154628846c68e59186235ba510d2610d42178ca3d8a211ad23b8c72c8c311b892886350867d24c236cc6d085e328f6310c6db820d04a2288434e4db79dc637f472c808126c237126d9c5e328f60d9c1ae82b305c21a747718e592d1e3712621c5e31dfa310c6d7c2b30d393686389870f1b5d310e7a18e1f1cb202049b08de694430acc930860d0c9a1c3c38886a51b421be451087190d02310a6d0d2610bc6368434a897b10cd36867a38e231cb202049b08dea9a471a842f18e6898531a842f1808d28f630a47948f091b4a21c49308e591ba230c614b93228d9749843654c29918a) (ReplayFast.packedGroup 6 0x5852651c38503e1310e2008fcc8f270de43c98c6696a313b48664a138e1e074c2b69224941348b40f049ff8aea11ec42f49479fae092487e48d383361b2427f45d388fe237226fc8591152319a256cc430b390fde614859e877712142cf43b78aee59921b0c17d2c8100b6088868c804f0fdc2cc400380061d6c2d883b711ba12b4001802d0e1e234c504843506c2009a016c5650e1e0eec1de8ca2804f284c013802d0232255c07f800320b636cc4f54361804e007c4a3930306c112b6acd8002876f122c5044361a4960d846bd40039b92296c6eb8a130ac628a45a8893106fe073438385d313fe0ee400f83b7005a000c3a485b10916237407680cf0efa407c80e90230f6612b43ce84df0e7628fa6ebc5890b5a1d240014b5183a6159c5a84dc994b6000c5318a5b0e9a27aa6dbca1b2b02266a5a4c58709f1234e2e989ff1692234c4f588dd1426296c2ae84450e0e0dd400187490e9a298c2c495830e7654ac2b38a3f145224c42bd8499039a507c3be48d3876e0ee421b8b4907760ef4387856513d623745098db311a6255c651c1d51945234e013802d03e603fc08c8df311a536ce5f98a630b021c241c785650e9216b42c3858b123e28fc4ab8a29039e3a947134b4987720edc504848b086d26665098667133128262e989fe89f7161c27d45d38ba62d245044da58b1636862b385ac9b3717bcb354a099b360ee45048415224d366e1db83fd0812445a6c4c27701c9328e2c5854a984f14bc0f64c1188d241422e9c3b9224a0fe42e985cb0c920edc606d13f07fe44525a4c3f90ba6172c3244b0193d61d3c5314a0987720edc888491f8d82247a494ca630e96296a48fc3b7077a4d4239dc58d0e7523ee1fe8fc4919b445489284011f9520561dc83bd2c4d10ee1ce92128007119400185671261000e001871708ca16c421d8815119a2d4448f85d90ba60ee41db85ab260e10dc34485870dee23ec4948a0788be457a47dc5d90ba61a241dc912b08c6413447d89309253118422f9057228623ec2708928923f0ee41db9133224616ac21b85870dee580c89d48fb876e0ee421b84390062009c00f802d0232050445b86fd2715000e00188cd887627fa001ca130e2e119421d88150bb2172c33888cd091611dc58085d307720edc22a86671332237449883810ace2d44531868911a60d9c0018e8d1d520aa423482e302761e444f58801245d234e2ec85d316a21a2424583b9004e0eec1de802d128e152c89891610b1611a408c905a919b456c7508946902b17642e5801f076e00b40e98e87123e23ec24580ed124619c46dd84551d3d10ee1dc83b7102a233421d88d2919b0ee474683ff119a3a72469c8d3128e0ee446686ca928f0eec1de85a50b4e152a469c815077244c41fe9148902b2c041dc83b71029119623283b9076e23344699111222e102488a48d388ca233446983fd07fe44fa469c465077223348938415224923361dc88cd0e0644c2466c8cd07fa1c0c8a448cd876e1c0c8904815a222100c88a456f82fa41e22a0d23d155911962b78ca313fe11941dc83b7091650b421b44658a8211946088815119a2d2451448cda266169c8a44815803e076c01680ed08ca30445038c0d16921edc40a88cd11a63a6474a922516a2162c50d9409128d2336a3980cf1199281e2a08a28902b0eec1de886d207a169481f45418a8215bc651473b87720ef440a456f8ade119439d88590f5622a43c084551c811cee6088561075915be60885610e76167c2b8856e8e7711941db8859181a309c503456f87720ef42cf85730aee282440a8a1a88cb30445808561076e11946138859075a328a258c0cf2a5d119651484ab08ca3044580856103b61c5c1db856f1b1215d42cf88590f5622a47c1921d096e3ccc798922488cb30442b081cd0e0e15c46c4859f10ae21643d588a91f0648746cd84b1096e21242ec85d307720edc8ea91c308ca474439d86889b370edc2b88c110ac236242cf8859184e28a26c4cc1119462c066c48b01076e16942d38e891d0e48926c4c3b7222535ce3d688330979348e1c783a6982330a465181db0062007c2a08191076e284c514890918224b22651c5d90ba6172c2ee8de8988f114c88c4c43947e14145144c3186fe1eac4548f410f0130a623d8a12984f1eac4548e0b1f053046228844f169d30363d588a91f0612e490e4541876e0ef42b1854109a21a940b88e708a830edc1de854096a31c442c49224969f3b947204b49896612d47384b01876e448257dc04b1cc92bc62f7953690234f7420888109547183c20a93ce864b0c949714a2f829e3d72510c5c5298d26760c0817b16a125be6088b4902fa2bc24b5c0792709026e092809a91430184096841f013d1e1e228878690f70aac63548738bda3962365c6cb227e44cc2029124908b211485084e5225d211627184e12159210e421907309664202421c4b7096a447240cc46120b11c663608eac8d971b2c89a840922451b2e20d8403224d1a8602483cc8d27538c00144d79b56365c2708d90845f109c9fa408d8b561d72037c4e11871000e26b84770006022c4ce94372d4201bc4ce94370006135ca3d808d045e178c3498f051dc6019455188a5056659ec79f469389ae01bca3d8003133a50dc046822f2d3a49844388dd51dbe0964a8e422f9e6e3c4c778803d0bda)))) (q (q (ReplayFast.packedGroup 6 0x284e349825504b236024f7c6f90d2625ac4f78e7d1d663a647168e8904aa183c9de49ab93563a124f7c00312d601e410a83670a8e0d8c2a1805128be0cacb41943493573adc046899b13de1bfc37c89ab1426286c7d68a169437092c3098421081a00ec7a796891f02286c6b48e0f0296123a50dc70f0f9e1a44949886f258e4acc13786771ef9285e12586130e2a1c3c6d38dab1b2e1a5420484151b223634b448da3142e4a4c43892b31b3e18043384a178496184c105870f03b235dc02d89671b3e088c32692b31ade21c4437815110ce1a445088005001a296446d800b2b2e08ea509c24b0c2618fc438886f10ee4a4c34893311426092c032803b0d3a521400582b3024649d24d5ceb7011a1be44cd896f135630b412b8a139f5a35f24d5c53d0a86284c7768fad2cfe26ac7a74a138a7a150c20484150842284c7d689ab1b21284e7738ee31b0a01ec02889f382a602ba4f7c6ff13bd27ae4b78e9c93bf1a4c2f485e51da9274ea77863f0c1e3c02046ceb70a7a14d43878711011926ae19589aa939f397c3099454936f1a4c73e8ea91d3a35d46de49af8df213f24d5c4fd15a5257634989ab12ba3b324d5c27704ea377a4d0c69306ce0d5c153889d1cb126760a080ac93371a4c73e497d8bda012413b95de92df1c0c75b495d84f23702498c0492875247e65786811aad2476b558c9e921f049c468490982d248a41a781ec875b11fc1d648ef871a0dcc2aa81e30f5656d477541df82fa077a46ece1b241e34d2468c25504ea2fc240ac00301c64e6a39dc0032be200cc06e818e8bbb26744b745d385de31ca2e5c0030c065762256c01b265911968e484651f9a093487a446584b2093c7e043f79e0e482c95b43b985ea0eaa018c4ed2249007e17992968007007c001890f149d007e73984651262174c00f89cf1c8d007e35285cb0062007c2ee83b9032a461436343bd8ff657721dcc91f12121cec25685d307720ef428583f713a629a4521836f0aee0e3c1d387fb116a234cb32895d0d924c2a1fbc73b095a154c70b88b110460fdc2b888151d4912b62e9846511de2474288873b13be27cc48f89cf0aee26dc4f786a506f2154c38e88b11046167c25688d08ba727ac25688dd0ba60bd44be499986ea0e9a2e9c4ad24ae174c2904963916a3c1a232c1db0062007c232819112c623bc4ef817d0a2241e24b1c4651c8e1cec5318555119624de43188051a45119648f8464925304441ce892384c60bec16e491786de0e9a469d20d116a1684469966491cf2014aee45d98b1e10ea256c4ad1ce5164e2c4873e895b27ac47385d9123e576c39d8df1121e12b448b8857241a22d42c98936922f576c1fb45938772599436484ff03363932256c73b1be216542c984ad1426215c90689091342258cb0a8a48921f1cec58045d98bb214bc40a8e4a8bb31cec49485d891cf1cec473852f0ae2163c491890f1492142c48b892914d238a450d8bf508f6217c4cd49178e76245c49b8b010b3924de39d891f146a243c42c87ab1332417449b49238e9e248c48f8917133226863a78c290b3e21643d5890912624174514499980620d32491c73b0bb3165452d8bf50bb2172c33c875d1331245eaed891f142d239e21d81d50e7626ac3878a13244a15a458085751246215c42c88b50f56239c48b905d146a3c1c4d049ab8e7624a477e885710b222d445489af13563c1c5348dd71b6d26be4d78e289dfb1cec49485751247248c1fb4d2386e6348a778c0f71de13b7e33882aa94b73b7c52d49af9e0e26ba77cd04f227211a48914ef5a1f6457c15d90589de355f47b04ee581ce0a9a1ddc57707753b7e39d89289d7b0e543f64947928e43a2608d14318224492757d02921ca09fc8aa4ea58aee15cc5244917926e3c1c48b48e7921e3c1c4734d5f8bda357a73cc3930d02040485e4e5986ce396273ac559093206044564e738006293a738c74f2be938e671c96149cdf45d48c3824f22d90d862888360879f09dc1e7443b822210ea736c451089e409a4ccc99922b5296e498846588ca296a4ccc99914b5399688995fb226d396634982a89247248c3878a169c5329a423289369be315dc2bc8962947f448c89984e32145273e2b5938a92af0444a0a473b8e7624244ab8df10a9a28fc2b9850b1e9a50443a48a5b0b3a38a442c856b115228a463389ce92af0e6c72c92b912ae39947254e698aaa37fa732c90913d6273c51f850b034658543db87b90f560fc4adf81c5126206041c2946b14513986b0a8e5da41e577272cc7550e76392e2ba8e4a9c9b16844ab4e4b985224244ab89eb147e296c2a98e1e9247153449181d32449391e48485111451390e2aa83732cb538fe2a983752cb538ee24891f29c5324c471489ea935f245c23289ae9c6f3fb40be91669c531d442324e2387c211aa70fc50b1bf6585270bc7511e55384e23d859e9be307546f84e0b86e614442cd925b1fd938161d092b8915715544554a178aa6154450b4e018202519a6ffc59b24b656fa6fed18b237e091c8d34dfb8f6a166a6fbc3912c71234623f88d09beb05ec0e24df3a56e1114082847b242d248e2aa8551124537c6388918e805b505401680f49bcf4fb4aad84be9bb702640e44dd78062007c1c08dd68fc7097408287e29baf039c9df819503d1372642190789b67160c0e784991bfe) (q (ReplayFast.packedGroup 6 0x403a4fdcfed0a121ea490689fa9bdb085c10c80ff1c4e37b4b1049fb8eb61594a98958311aa502452248f18eb615947a188f10a261424a9885b1091627ea478cf430eb61594a9885b111fa122c28388f09e87061483c492791be00bc00e818f13961d6c2b28f33124a060483c85092a62249a490c91301a2248279fc845224a451c27690a49e7742d485991769e6f15943ad8a8512a53cce3ad8565003a00bc36095a7031e3332798c75b2a993c6e36092109e2f0ddca3649718b1a52c24b6c1d30e1e0e1491c46f1824625b44b2898505ea1bc24b6c1231e2e25b2378c3050de125b64b88f1b024625b4179830520353c6e091801d005603ba4b8cf1b132a03444b84f2d8e9e1d345284f29a2d20eaa791c45f20993c7e78e90e304ea442278ec27f04f2435a4ddc9bb0d5e280a78dc123132a3c5e17886f102460c12378c21521d6084c86b801d004a09240558fc28ddf237c06688e489471bbc39f40918de216342518a5b01212d8606880cf16c13c4eb318ab89e1f11fc53c4f098b2a537c58f4a2985ba28a416b4f0588f62b72780c2dd25ea045277ec021002e03b2777d27b1f05374e6e981f69bff15e42aa85151bfd3bb62af80cf2c353bae38385590ecd3b9e1ce93449dc7239c4314edd9c4e11fc78e42898346142c1444ed985da45aa76ac39d022207fa768c39d1c4114ae2ab852a9d9b2ac43fd4e5d86ea3972763c2e525a53b0e3ac8de69d77161c75bc75b0b591ed6a0487b507593aa6285859c9d4b484c7b98a349d3b15cc6b74e8d894e06b427e46ed8dde1bb42f048858a162212744c555119539f61ba956c9cef0dcc0668eef2c4539ce3a789169cc756646e887ec8b97098c2e54e4d84c6248c17d85cb85ae48dc2e582a69c970f842784a0986e628246914e4989a6505c26747a583921e941d34e4785da3d2a4b1c9630ff523763a688dc8e7f163439f4e29871e0dbc2b0874d28d938862c593450006080a70dc56d2b0a2cbc31494a692cf15942c385a928661b04b1d953f2aa6016c4b34e17871a383e93e81f69c13161c6d04df986ea39826f8c5890aca1d0c0cc87449bd758b495b4de78ace564a6ebc55b1bad378e24585b09baf06146f34dd190661ee2151c03b04920194a7c93ae85230a44151836a9b9b3084620874d187d37162c4868e9b830a0c46b4db7853a0c126d5c24d2675369e30885e707fe18e2440c03d082601944404da3817a014c0014d9fa4260d3c0f74d978aca162c1c281ed2a1e56f49a28203017a000a314c38328525304931866d0bc1066631492630c9e066249ec6e5127907760bd8e4903b9364631093ea9b1b1d8c32786bd0cf13616022863d27ca21c40c094508d4317d425a86a0980701846014d81837621b26bbc08125051a7e327862b0bc1131634f84c50d8d35d689d9059025a3f526b7c54f0b3935a62c393d2999b4c7ca954c298af256a42cd42a180aa0a84ad2486990d213b49b946ab8be20ebc07282250d56197a5ffc14526192fc602b8e3507ba2c06302872c94df1944534c0bf0891000e00192148d77000c35d4a6380064ab252dc0031c41293e00193ee822b000c08a4a498006398a521c0031ced28d60018a6e8db7000c36d4a29800657623b1c0030ec51ba600186e89437000cadd4a17800649b206fc00301bd284e001956093df000c97249eb80064bf24e9c00325e1273e00192b48333000c0cc45e180061782019c003006526de2098ccc93570a7cb4645cfa502173c22449a1a9fe1e124cec58d0dc61cfa4c0c1491db925be09b94ce92bb57b4a7448fb8c3e50f4a2248ad915a23ec7e348ad882e102c88848a38932224e2ac88ac90f301441eb486d8076018c050454582ca01342a246d79ace1b5c01b408d93d6224c4d5808d11463adc37f86f913be21b421096811f123bb4b44860f1f0221e4607486d912626ac4518c2c8f0b0194a42408d912626ac046896f1d6e1e14b44895d10da1524b4489b692bb0b8c1b3835d05b2228c6c296911b4521b6b4488a30d261bfc37c89df133a15244368deb1e02273c76c486dad12277c171836706ba0b6445186930c1e18ec438886d2526285c75d486d8c1e0d9c17183570d260a9c03d89df2d1221c443792930d222d1c436895d1342260472f92c71bc6000499d4981841a1a4c7688ed5056e193434a898110cd21b61b382e306ae1a4c15387150e1e087c4368673290217149958df890db151c29e85350a8621b420a8dcc93431a4c7668e5f295e377a4cec2e306ce0d7416c88a31b462ffc60447859356224c171808d1d6e1e144d086ff13be5a4cb3e967311461a4c028899d1d863b9c31d887110de4a4c3488e5f168e3744704814f26192676b3e80512ce6228c17186930a8e14f429a854308123b1c31d887110de4a4c3488e5f2cde21b403a899c93432684b3e47859356224c0468eb711461bfc37c89df13a621bc34889ef1e021e147b149ef8a8614f427c88a31426150c29e84f90d26274c438886f25261a444f78ec31dce397c5a38dd11c12053c0258edc93df27bca1f8eec942f397c6e24a13942636446cb89ef89c230aa449c9ab011a3adc34986f913de284c9388a171b0236ac6c885e90c1e5a4c37f93191b4e365c437869509c2224c36a4a17a4e25a044d58eb7011a27bc50986f90d2639f47598e8d1d3217a49b2933d25a9) (ReplayFast.packedGroup 6 0x7401580ed127d25661cb8336927f085c10982e3127e0e0c15349519c4e254a4a4c39912d9235e3a488f305c6235c46c89e712a615e43a488fd81fe3ca246bc38905c625444f188d7138a0dbc77f48f7890a283a07ec93d01fa3b4a479c34f042e084c47b82af029a23cc4bc48f791fa0bec1c4874905c623dc49689e706e60ea43fd920d134e4adc4a94939842a084c87c90e504964532486c3730abe078247ec2fb0e920b8c47b892d13ce0e8447e8a5e9203159498348fd86e60e247a289a691ef176c2e695510ce123ce10a82131ebd23863778a508b871ab435485c2919b1d4449685551396085400e802f042623dc466817b1e2e532c0c7906d20de0e341238938919b23dc3a888cd125a0dcc47988fd12be12841b9801d005e0e9c6c3818f11c224343fd86a5242214bc55848fd92e2066c470838d1e0123ce47b821511e61b941cd94d891e71d444e5892d11ee257c1b988f30ea24b3a47bc751139624b41b983991c2e23dc47988fd0d922404486838f28de0eda480c7511c5256fc52287ab10b2221247ec751042a086419b819b1a462434522817b0a163bba479c5550ffa200c3d588a9104656fc3c088fd0ae6167c7a088f291ef385c1cc89cb125a085410c86e5124a0cdc1c3819b11ee218c48087fd0f5626fa480c7510aaa0dcc10983a707560d0c1718ecf0f4224140bd8885294a070c129897691ef1ecc4df48cd920224b41b98959119a28ac4e893ed0f561ff442c96491482276c1d348cd939651cc2aa88cd11ee168c78b87ab071a21644a488851c2e28724acc9010dde24b452889c528e6288a480c6ef125a25644d18a3714a2271451186af0932375c284890093471d4452b49598e9224b45328751134628ac4e886e325724fb43e9839f0f52256473f89ac94cb1bbc796874927aa29524edc38d071e25644ed8a6493871a944e14f47819a033c4c44f438932375a79bcf07134d3cce2c582029e3f1fec90688b514053c762a983ac91e323c41d44f018af2374a764c67b0ac654ca737cf1f204e37f678e901704ee406a493c927068649126dfc2751b7d361e91583a6924b07544924ca386e645c482e4a03a6be4bfcaca49db8732085410c81b52be5270e0b8963a85770aec15c918c91d3085410b839d11d126fe49695bf120926ee3a78a5e93471d443a78a64931b14446b749258e220e8491c48f19006208c1d648cd91e2233447b48f191e224944df494d8ada328a49fc9e71e92236249ec5791d912466245867a91d708541098dfc91d3044416b48e5842a084c73748df8822493a46ac5db0baa17342ef8de8919b23a40c288de8ddf279c37785db0b9a007401785df04263d3c475856713962334363819503da0e0433c88d5123224f433388e50302263249ec8f30302280a48cd0e3062a455a46ad07d21021abc4dd8667131923367a78f3711d6159cac1837511aa241452f88cd1cc2577451d87fb0b0e3faa475cf4f0dde173400e802f0bbe063c48c86c711d6272c49e8181124b05ec492493da1021abc4e189338eb224f248cc5632b063d3c482892d14be38a44e548cd8dde272c1b785672b06076c46c8f4312a624cc52f8737134e0b947a348ad915a233246ac8d50b1624643ac893f0b5611dc3a489050246007410b802f005652241cc93451c7a3c0407b82e313ce1dd404a8978927f173400e85b30ac6159c4ed48d592321d643a481230dde173400e8905127e16cc4f388d5264e25344d183dc927f279c37789190e921d644828d870246235400e802f005603b40778567070207b40ca86ff2a7d235646a893e93b700bc00e818f0dde17342ef89da9b0f24643ac9489024600940158119042a085c6c38f33240a543c180834f05c1276e36388eb1ece276a799c02f003a063c48c87591ee21bfc26a4d878dde176c2e682131dbe085409180250056046448c875929120b6c3a48d8692333ccc2b381230dde54c47bb85890b1616c409189e714ae272c48c8f5711aa2bd27bbc5672a62074c00e802f0bbe54ac0ca88b7095207b41ab83810f471e8c2a54f33920a24f43778a57125a272c79989e69ee300bc00e818f0dde17342ef86c711d6276c1ee8f6693b7276c4e189be9ed70464ad14f6791e23722475c8eb11ed3d8e4f3891914ad3d7e3818f5ba1aa4a8487a824921c13d5e2ea85cd042a084c87490fd049609248a9964d1fad3d4e27091309e9f1bbc52b4f4b8702379e33895ea9267162c3a48de712653d2617989949b0f265452f8d87134d24ce6d089329e8f258c9694f43aab2265279bc749127a24626fcc5632b05379e3a489191bce24b2518c8d901fa269a4e1ca2b124a38a451849b38eb238124d1c6eb1ad125362ea8025254923560178025037208541b7895f074e1fec90688b513662534522959526be27d433e80f70d92290491d88d511ba268a4d9c36f1cc2254a49fc9b3127e27446fc89c292bf0e341c7895e9e6738a452f4e17842a08641cc81b50dd60cda6f6c38f0e9a249a4fdc39f0d19249e6339221122d24663a68a5e91d71bbc474890b11be23aca3987490e9a24f448648f182fa060448c48c98afe068c70b46ef8dde569c017834c8ddf272c00e802f031e3cdc49386ef1e662892377c377030a23c437789fb20f11bbe9c8818503e61c3c012802b11924fb43d4920d023237b407f83830dde))) (q (ReplayFast.packedGroup 6 0x3c24fdc60d042a04dc20f94c30c7a018c43b90ad2662368c051908313c707048a342b1a28e18dc1fc911f056244bc21b8153102e43ec3089453009a420c4038809259a4ea44edc32b2159205e308824b21ce013c79c945b22b242b49d4881724c221cc815829728b10ac61fc842b22760ac487d86130496439c79c80b522b21a9c8b142b1a7fa18cc8af82b113a7118c82c49d1828e272e3088c53277a21bc84192cd11d24ea485649c5838206fc8418da3215926fe2ae84450a5926b61c295f6863f00f420b939482df0cac18f816e934b114c2f782231c8a19aa44cc255113126460eb80df2c51262691f89d2930b0e5c13182d704821c3c1c1898501be075ca03498587061c3c1cb82632c524aac72649658b1a1b8c3aa839f0e8525261b987fb0ffa48343d585a1037a0782148c693052124e61b78e6083bf156c0ef4913881e59e2485c065273916be2b185ae920b01946d548f38ad23c6a474c04d28b523862c78e8c918f25b46cb46a386b21a8a461c3571cb11f7e21593c48f8f0dfc91147c58e1e3c52275c1cf09d51d5e0208de08ddb1a4ca4844f78b2213da35bc3831f411a8e1b38a428d2f1634376874286770e14a35431386221a8a186c75528d50c261c6801e85931fec48b42b9894a134213ed6370b3909ee1c695d284e30854a6c42199cfe215a076c7571be10366076899505c6279c4a480d9134e0bb446c42098e1e52fa06cc2e30426085c07e80d9125a0db44e582090716295c2b0946d120908261718213042e03f437789ad119a2692079c0cf169d03b64f3899501e608240ed80ed0412076c07985db0b9a084c17193911dbd082607985db0b9a0b8c28e8f4b125903ce10b821305c603f449682e3042608541b98209071a03ccaee87fb0ffa200c90687ab1d9e208c10c890b11c215542bc85a10b4606f42ce4219842e0864109870f070657ac153865b018e00fc4a8836b073e2862104c8e912a5058e1cf836a81fb0e0477240f39e3e577204dd35f05725652015c02b013603cc8b0839b1ec503ce015839b0dde1d7204dc09b0e7a522204dc09b0056176c2ea89fb1ec503662ed85cd1bcd026e04d802b069e176c2e68de7042a43f410990e9221e091c01585db0b9a19cc8ad827712c9026e2ed85d5013500ae2ed85d5129200ac04dc2cb0d1900ae016916100561c0c49c402b8a3a2524016916111e600ac7e8814d2052054c89c809b028e415c05b821321ca01044c4806b061209f47538ea305c603f438b8389041209c4079872322ba0af413d89e707521fd43fe89bf0d2e0c4c3d587c50f8e1f243c4888f01b21adc2ad81e102c6230c3b542bd80820af2079c2131d5e265204dc5db0b9a0b22015c02d22c2084c87283090a3a2524479898901fa0d3c2ed85cd003a00ac12480f313ce031c924851d129200b44c4821321ca4584479824904e209f47538ea30712026a164c4531389026e04d89130fe90af696092c681372524016898922c209f43ef851d11e60b8c1c4834f06960cec1d487fd0f56026c82b82bd0592269a04dc21321ca092401691610612147407e85db0b9a0074015809b01e740a40a891390cea03cc8aa856d230a1cb4281911b089e220204dc02d22c2084c8728309018e492404d43098bde17cc4c8915484e309c44b2409b816e084c872803b049201ac01691610e2e08244df87c10f8e1f244c2888f2662453404d88c7125a1d7c82e86fd06120c3435b915c937f088c112915506262646391915c930b184c03594eb0f8109f628e802d22c223cc17183890ff6264410990e50bb617344df898504fa271633a9154937f00b44ddc2e3075526c689c911b089e45524c8c3a913cd26262ed85d5042a43f497d90f892270dc41b98912929325244bc497f9de23d8482b82b7208d257e2f982a292a3157cb0d4949805a0854109893b21fa43a4123910e91cb085447289492322092c8de4949848e09548d1493b8426085438192ca805b176c2ea85cd0bbe00b447bc6ef1bd100b63a4802d137522ae9f689ca805b132428e802d0bb6175410a868d073e4ae437294d8805b176c2ea802c8a3b236407ec6ef115625b428e80fd0742271207ec1230a3a1d2437788ab24923704063896d12760e7c47b80fc9277147437789c48a3b279c46a88ab12da0e2410a893b05c60bb44d3839f073a23dc5078a5f12a61544abb92ff0a3924ee4559249018e25b4377895106e224ec4a488aa927722ac92480c712da0e24377812308fe3b744e8893b11ae3ea24a8c38907521fec906895f071225424afc8010f221fec45a839d07423cdc4d848ab842e1c3c455895f073a08640ea836b07061bc24afc9e712a624b41c683731e32283a49ac373071a15e472183a902523aaa455c123115652e49c889bf13b624b2490c55506e625da455c92d11aa048c37780ed11ee24d44929415070603dc4558920926b24b446a812301da24d44af89e6926b26ec47b89e70aaa0dcc4bb893491ab1bbc46a4921924226444bf89131312261424282ed0f1e3c2a4e8d2490246176c2e689d1236619d24edd011019e283a49aca191d7224d24e8d585272103f64f38953134e0bb407e49b194aa26c423f8ed8938b1d2414189bb9376279a4dfca3112a525de1c789768efb0ddc3be49778e9e5812490cf471241257e1c7838b136124fe7888f0a81db) (q (ReplayFast.packedGroup 6 0x4a547ea90e70142451a01bc0371031022601b90590bf602247ea84af08664e343c340d7a0b212bc89785fb0866035a044c037011203ae82c85fb01d610bc9c693630f0f457c3abc469225d03ae82c913b08c203aa044c03720b202248568085225e04cc2fd842f01af4e34234915e8113420c8a381c1006e066c045914701ae439c38590fb01120924312842515e635c420e913a8e17416431380871ae21a76897813388c244ea06bc0170116451c82c8e5b20560494a46808909fe21143138a771ae2055a01bc037002e01fc87d813328c2439a01bc03700e752cc8734037a10600dc87d936f221a01cc89d94b5292a10bc815912f228e02847ea80511301028609881c100ce37741234073a28e420c01b90fb01424dbc88680d70d3a01cc7ea469d84a604dc20e8aaa81af109406b45b588be133685b915e814311dc9b7910d0c4e085402285fb0246451c05083f9086610947ea815f225e0704033845f15e237748af915922c6193c71a89cf0ce102869b79147221a02847ea84af01af42dc503912e8143048c23b80450116094c20e81c102be028c44e877b22b24a4c6cd40378082443411d8fd504920284897842529ea52548af913b006e050c81589a501ae4562050c041221a08ec7ea8045044644ec0a594b52056278c3ab824900ca02844c1877922b24f4400c84cc84470104886823b1faa092401b84070246050c3c2845f20561dec8af9293059a50c4111915882670104886823b1faa092401d807d010242b48978197228d03ae94e912e806f0104886812f22a208ec7ea824900ca25cc0998425225e03ac26d92f9103a1f543c18cab006e0acc9b0902a81d70104886812f22a208ec7ea8249007604cc212912f228e065c85689730b6a420c0328eb11d661a743bc8037014240ac4e280eb262a0e6491c469d80824434097915104763f541248133084a50fc89745b580824434097915104763f54124914700ca4eac3bd929303b2091e3809162826704bc8a88041221a08ec7ea824912e617ec555813326ea40aa11dc075028e5132097c12f205608ec7ea824700ea0104886814300ae092c30985e90c7a21bca418a2b225d08ee097902b008244340a180bd0e16456420f8dd510de1a44a7d412f825e3f5420f8133134104be020910d00a22222039c051015d0106020912f00e63f5411d911f095e454409790590fd6457c15b85b502460504468902a8b6b08ec88f80731faa010489782bd80a228c2123c41b228d04be0398fd5008244bc11d911f095e454415e913b084e091c15a8b47121e04bc3e8902b0fd2227417b827722b10af60398fd5008244bc11d911f095e454430985e9048e0af4b349058857b01cc7ea8041225e08ec88f8051084e260211dc0731faa08ec82c85b52276052415e45b5847641640398fd5008244bc12385b522be53d41fc842d0f0e4544a34902a8b6b08ec82c80731faa010489782470c3216d43c3902b00960504a259151085a29022dac041225e01cc7ea807b07f210449479150857b08ec82c804900e63f54020912f048e52543ef915122be0af4005929310e24e84249c415228d0af613782752aaa40aa11dc0731faa0104897807b047644ec6d6937d22a108ee0398fd5047640ac0208549225d08ee03585f500e63f54020912f048e09d4a848127016e1f0415e869108a24cec89d812b8fbe457a039c073223e0f6c11d915100e6447c2fa803b00ca0104897824702564164a4a913b026e288c44092eb22be113c137938122b104ae0958492847701cc88f85f500ca01048978613083225f434e88a522b20acc540915e80e700ec0328041225e091c03991510bd2184c11d933b168e457c82c94f507f2108c2de913a847700ec3e78691252621ec72f8d9b07f240ac44e915880e700ec0328041225e091c21280731432416415a8c030ef61de494986911b3608ec8ac85b5113a52048154a19808244bca4a94f52276288c8af4973883a451a039d147083a01cc89d4493856a091c2498d9b01ca4564137869d12e6454234ec2470c26106434e869110f525ce9c0915f07b62872249c7c92662300c1edc417228d01ce020912f292a10a431282e3095e17eca5a81552522005c381849307de562c1ed4041808201cc7ea87578816451a039c04100e6447c34dc3fd228d01ce57b8a44808329140398fd5008244ec21a8a43016501ce522861f00e600ec50c913b0d3640ac3ab813112e617bc50e82b322b250c48af4a198076291430f8073048e117c09b915f0f0a18843bd877925261a446cd823b22b20acc9ad469b8076291412394b5223e17d434d87790f82300c6cd92c720b245641378a188d37187c0398691267608ec34d915f056641643478145017a04749e8807d269929168a88a450812451a522c61f00e6091ca75887b8bd24d3a10dc69129062d1c82c40418c3e091c2309059008245442f48db5113221bca41902a8083091c230905900ea0104815804b290605043e094b7289a447a020c24708be457c30f807305c6086c063878704ea447c21980410f821a4411d82b3286221ea020c0411b3636448ac4a438c3e091c0a781492056416413a80410d3648643e7911f25262bdc005915094834e3c9628247228e28de27f8845185528c603d8a2b884e02b2511c137143b1e14977890494332ffc0a286772b7a) (ReplayFast.packedGroup 6 0x4a4af482fe826700dc88f83cb089e11448ac86cf205504be87d915f1dea5282094c037223e035c87d8041221a019401e86d7136e40ac8ac8053270226ac8af949f20b1035e0cb90e7026604a47ea80d721060cac0978701215a203c8a3916302c21e6436c4197832e04a47ea81d9221a04c4a02902a83b3065c0948fd526de396c82c81252055065e09981291faa00dc88f80d72106011c0cb905900c20764409878307b602720cbc197026604a47ea8037223e035c8418047292a44bc2008067013a1dec93081d9825204bc7ea4197825244ec0cb913b1faa04dc6ba936f2219065e0948fd5065642b40318037223e104c09980d72106011c04e877b24c23014123413382523f5406b90830376276a094c037223e035c84180470c4e51dc87381332056065c82c80b703b244ec2288129044644349fe915f044e036c13f9159131610b43ab422788a217d43c5878910fe20343358d6722b20fe44c54223a0b240ac89d8037223e114413a8f8b0f1220346b3840f228d076601b911f008e10d49f5915908aa09fc111910d1f1607643c5912f10fe1f7c9c4915e844710d47d641d9806e447c34d82f8832f04cc8158037223e01e4313936f216e44348af8197227610d4a4a93eb225e456434d8d5e832f117c0cb413380f2012c0ec87390265076621a94ae8267416403c913b065604cc0cbd37d225d04ce8568069006e447ca3b90e70bea035c84183df07f6451c422879a81d74ff48af40d7842a03ac26d813301ae3f5403c804d27e6451c9578397108a05944748c01006627bc90982690a761cec06240d7832e035c099c0eb03b210a4099914683b3451c07584db15a604ce195884481d703ac0998fd5086a25aa099c037223e0cac856812f101e4a14380914722c6105c0df84b30a3504be01b911f0e02451c622916281d744ec0758fd512d610b489785b5103103aea7290e701af44ec01b911f0826012419590ad0e06459438091470b2e458c0df9254806f00dc0758fd5025e454421981d9025e45440758fd50266443411d80d6826700dc09791510082065a097c133025e44bca7190e70446206c43b85e907f2184431c4223a9c6439c0758fd5026610c489d914707f204bc8978611006e4ea423090ad20b223a40a38141221a2264815412f81d63f54257842702664542075c037025e45440758197a9ca439a075c03b006e04bc8a891470bf6016ca4683d9225e10bc89d80eb21f609240cb90ad08c2416403e822281d700dc0979151228e016ca4685fb07b210bc89d83dd09560fe419590ad09fe21141138253221a4dbc38580ea844f06fc4368c330efe4a1423d8518825f04bc87d823d225e451c3e790e7044e1bca3e6c3f9288904be097933110ee094409983f9006e140ca069162825f094409983f901161f3c87385e90f0a04bc21187cd225d04be89d812f1ae908f6043823c8f9f022401b45e588d2416211ec13307f2108c89d85e522be183411e910d29c6439c12b803b288a21dc99888a120b20b146b6423d8266108c89d914707f2096411e45e58bca096498e910c8bcb04cc211913b228e0fe498e910d047b25bc113c1bf13b504ce01b81330112439a099c23d21f604cc7ea8227228e1f3c4ed423d82663f540328227006e486c8b185e5228e108411e47cf884206fc5794133806e25ac9c290fb00ea01ec0209059225e44347d68132844f00dc04490e704ae092c7ea81d992d643ea044c6091e7901ce3088787225d00e603d869c806f022401b915100e64434113912f0f0e451c0ec8fd50842420c2f4825700724ecc87d4039806e45440ec8fd504ae17a4039910d044e44bc3c39083228e07042108039065642b45798d6d00c6108c1628d7529851e1e309860d21f6457c043931c844f00dc8a886112106451c0ec8fd50382108401c8073221a3ac411390e700ba51fc8b185e5096e480c9dc8251215a43ec04186ec844f070437941d9a28e07648738787225e00dc8a88611044e17a49a1803722a218440288073221a4ea4856947928b610c40a3881922751e1e02884272d490b5693890fa844f0144039910d006e45441fc8409083644bc89d807b13e5076630480510461028605a916280e701cc044d4e321cd01ce0399059006e45448418045008217a412a90fb01423f543e791590c02022443892931cbe002c0ec902b04de458c02b8e3517fe363489d89fb22bd02267ea915104aa0224113912e8113010487d915104aa18cc3c380890c660b549ad47cf9faa010487d915104aa01146cd87c925264cc44388227225e18cc3c38d8113b51e1e1fc932a844f1034a6a40a1808243ec8a8825501424a4c4388787044e44ba3c3c07f2799028612a8e5f00165124815407380e602847ea842708621a72050c07307f2538c873804121f600dc8a88255210601140308c031b8e02843bd93312056456494988770c0238d400581d904de458c6c68089a73e457a039d4e321ce010487d803722a209548418045011245646cd929310e200dc8a88073044f17a4308863a814300dc8a894e321ce095484180451b361f249988c030842451a044d4e321ce010487d803722a2420c12a8601113a40ac0938e5f0f924cc41ec80511faa089c4ed4073a4e244ba01bc089221a00dc89794ad21f601040394037811244348418037227652d4217902b15ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x512c4e9412580ce002c01c9151006e447c2159147225e27442f240d782a610ac039d147139644ba033c06722b2035c0398fd481af00e48a8825904ae443411690e680e7002c01c9151006e01cc873825505624432039c067133e4562033c03922a200dc88f8067221a096412782551faa43ec873807320560be46af84cd20b101ce05a916300f2002c01c9151006e447c7588eb316ee0b448af860d00e644bc21580d680e7117c517913a80cf002c01b803922a2019c87d825100e5019e00580370072454403390e704ae01ce1588fd480cf00dc88f803922a2179c7588067263a457c30686ed00aa1a2c81540679d623acc00b948f04560a2c192400b806e447c01c91510bce3ac40058fd500ce09641288257221a43ec8738073024a44ec11691590c7221c493088732056015414b815126d21bb2092c125225e00e48a88259221a01cc01b911f007a179c4088da7205621c4095926128564562092c03922a20964886807304ae439c12890fb006e447c2f38eb11d6636e45bb88112055019e0978067225e00dc88f800b1faa00f401c91510bce21c443b9261266204948158161227650ac450915920b253d48af860d032e44342de89fb21f5065e01b911f007245442f380af2d1e26aca6490e700a636148414161824a40ac0b0910d02a2123a0b0c877266221bc3488067225e00dc88f800b1faa00f401c915118064164a7a932b22be18cc60790fa824b00e48a88037223e002c7ea803d10e2498443b933100ce44bc9ee93ad22764164995863321f60194b29809e80cf00dc88f800b1faa00f401c915100ce314c43b9331013e048ca1e8124825f00dc88f803922a2179c98c863f225e00e48a8861305a904ae01c915104ae1b3c87340af80ca018c4ed90fa80e700e403991508017451c005803922a202bc8978611006e447c51b9655277a420a005d147001643ec01c91510256439c4b5908304aa44349fe915f015e44bc3088037223e201c40492cd275211a4856887d20b104ae057800b21f600dc0279147016a51e44b5884509aa210c27f8d1e825300e48a88037223e012c026804f2056420c87384b51b7d02be00582d480d70c3cabd400b8072454401b911f0c26002c873806b049e443405a8f3922c64564057912f118a035e89d86a7228d02be01b911f0016439c01c915100d6093c8868f3922b202bc815887310124b340279479215a184c9d49146815f002c873803922a201ac127910d006e447c06b814d225e205c8a3406b8016439c01b911f0072454405791591e72443403593e720b101ae05791590016439c79c910d00d644bc094913b0292123a094c03922a2184c01b911f0bce36d44378db1043640aa035c00b21ce02bc8ac8f39221a013c01c91510c2600dc88f806b20b2035c4c0902b1b6244ea035c037223e00e48a885e71b5a01ac89d88a5025502be00590e7007245443098037223e179c31e887124c221cc81580af225e035e01c9151006e447cad78549029a050489d910d1b5a4162057c037223e00e48a886130bce18f4438926110e640ac43786911956520c10d9059221a04040a68aaa801700e48a8824b001621c4094400b81ae44bc03d8041221a00dc88f80490072454412592612526002c137816110de1a440cb9159144204bc89d93dd2056012c0a680ae825f08d43ef932b20b201ac0974197807245441258037223e179c0249293044a002c930846717de01048868613041a022c1d7942b0cbe1154355913b09360c2c0e881530f2a04fc568416180724544094c0370e1a447a092c48f2275035e020910d01ae3eb489d40d78082443401b911f009200e48a8824b11f62aac0a388188073035c87d81251faa05848738041221a04a4841804d111241640cb93851f5a00e20cbc0d721f605848738041221a04947ea8129210601344449059086a10b434e412981ae43ec0b090e70082443409481251faa00dc88f91470d4220249668197086a10b489d912f08c24be482c84db108a117c03a814722be516c9e481b9059a006419381fd1c79065e0948037223e451c25a81710e0213546904161824a51dc7ea4129824a3f5401b911f07f2451c1fe938f225d049601b911f07b6035c87d8065006e447c01e91470252058484181c1032e439c0ec824d221a1c0472d916320561c0c2f88c050a3e459440985970f0644ec04e812528c2416400c80171ad5076601b911f01ae43ec8a3816121060704032831f048d065e03285f5049225720b0d14701ae43eca7290e70e0201048868249006e447c0329163096631146b28809102609bc34887830f0a048c17f82b3046d04a601b911f025245642f6819702c244320cbd14701ae43ec0328037223e0934020895d21ce53948414161a2be00dc88f80d721f618648a3806502c2539487382490e02458c62294eb1011058606b90fb228e00dc88f812922b217b484194e900ca257412490e71cb640ac22a880d0fe6457ca88826f26e104a606b90fb02520924126816121cd04a68af914701ae43ec032812921ce539484193ab0ef21a4448281619ca24432094c0d721f6457c01b911f007a01042fa910d025244ec0b0902b1b524164a4a814b225e0c1413792c7287e1f020b0c29f292d04a68a380d721f6019401b911f0bea25748418041221a186401e86d7293e40ac82c829f0286) (ReplayFast.packedGroup 6 0x764bc802b1276279c012897900560074017802d11ca02bc0758701165e063a057c97905de0362016c02d0049028634087e2804b279c012897905de04a406c4025815e00940978979005617542e68215003a00bc1098f6311ca3e6c38086490866063c0ca856b2a7d009637785d5004a49a44bc802b042a084c9658979005617542e6821504261c0437d80a10c9245d48c88f9b236223ac8e091bb07f2187c21984e1126246aa097c12901d725e40158215003a0094109908522ea23947cd80450e021bec47591c123760c5425b85f30d2a1ad4448818701620fe421992d7235502be1cd812e80ab3f7402a91a10492402a02ac25704963f92015c5db0baa17342ef88f713ce04cc1718575005624b41b9855500aa269c1c5819680ab00ac2ba81d113ce04cc02a82e30bb6175410a821705f625e40bb80af05c21a24075838d282a254a075c0eb141d02be496837307120e7c1ce83a914be1fec3fe8803241a22d43d58823015e55e2015c1d112da00ac1cb89a6805701540e8896d070a00ac4a983890ada279c09982e3256e48343fd929717ea2652015c925073a00ac52f8681134d07460e88a4b14ae279c09982e30aa615d41d588031046384c50741d183b21d640e841d98bb617542e685df11ee279c0e8813303b2295c1ba82e30aea154c0cbc197251107661c4812e83a3279c52b837505c6297c3778a4b0aa625dc0cbc47b141d05de0998055042a084c0a3816b9ebe251a0b0c385061904ce0168128825f4f543728f4d04e104ae1ad853f0e8904a637780a0824b39b480e40a18bb617542e685df014237a208dc0d51d8a2ab2075c92d2a82265206bce651cda311a057c6ef0bb617542e685df12a637a44968a5f0b4222ac2d18e8909ca28940b888f31475028e04a87748143268c4f3407f8ea238fa039c5532a96319a033c47f2279015628e8a5700aa0dd44f3405591aa279c28e8a570aa62364171875111e2165452b838b071e0e344d38a5f12a61bc4a2388cd0702074c3ae8711124a235c91c4041873a082201cc23300b2135201bc56b142e4842005c75b284d0026199833106d5000601c9151006e447c2498001001200dc01c843d00150026020910d007245443c38037223e019c01c91510bce4eec8a3806700023f5402a9059010201cc03f902b001206fc85680af06564ebc87d407f808244340008fd5007245446b093611b5e43ea039c037223e019c01c94d722a101568a3803922a2019c01b911f00023f542f3805526ba12ac98980011faa019c01c9151006e447c0308dc321064eb4a64902b037e014c98790ac80ab019c01c9151006e4fa488f4047abfa0d32020c001006e002c01c8441008243ec03380011faa00dc88f803d008e21dc9988c0320b201fc4389261252608547588eb300e621cc6c4902b21ce02f40a2930100aa046c1ce8115260a03bc167838106d605ac0b38c27040501ce8ac804121f6019c0008fd5006e447c01e804710ee4cc4601905900fe00e48a8887124c208542f39147188a358c8b190830bfe01cc0918131092240ac05e930100a63b4408d4073808e21c49308037223e00e48a885e71ac6420c03380011faa00f443b933118064164949804121f6085405189c520563cf4b0990e6808f019c01c864122a1010601b911f00ce00e48a885e729de00047ea8037223e00e48a891470082439c109806500ce21bc43b869126622d1ca64890b20b22714815400180ce002c01c915101ae443402390fb0082439c000913b0856451c8978073110e0282039c00b000244ec215912f0072454402390fb0c26035c8868067006e447c43780730436010c81540018002456406b910d008e43ec02090e7007245443098067006e447c6d88dad20564164152932e800300e48a8804721f6184c06b910d00ce002c01b911f0bce18f4b33887110de4164930807510e640aca418141017a44bc215913b285600049b58176808f035c8868067001600e48a88037223e011c308912f085644ec8a3812901d6456422783cf21ce08c430391632832244a075c03922a2002c0238611225e10ac89d91470c1a457c0338037223e193c320887124c24a4c9ee902b0d9e439c02480e525ae09bc8b185ff01d61d8a023c037223e019c01c9151008e179c31e8073227636c4815924f089e45644389261079a12ac949800b1d623acc8a3843712ea358c8b190830266439c072826f0da6039413785ff0c66012ca2181671ada0e5c4058a4901d71ae433c4073806e447c01c91510bce21c493083cd095621bc966800b0856451c8978d632752420c856854502ca4a2c873404780ce002c01c9151006e447c02180492056439c3679159008e113c89d842b029e01ca023c067006e447c01c91510bce0124873863d10e24984023908329c2458c09583c681af019c01b911f007245442f3812522b2035c89d844f01d618f446f8db110e2011c024902b24c2420c8738297078e583c8b1812b8966451a075c03922a2184c30680eb21f5035e033800b0072454401b80d7223d0496033803922a200dc88f812522be04ac89d81530fbe01ca095cf3921ce04948af93fd21f600e48a88613006e447c02480670256458c4ba91468257193c2ff8067006e447c01c91511b6240ac14f8674824b00dc88f8f3921ce019c01c91510c1a049489d8db12056)) (q (ReplayFast.packedGroup 6 0x9f41a383492871140604083b1224912d62ea85e1125e140425a433b8e920cea25ac4b507620ed42b984f110821e9c93344b58e920ec41da857309e21dc442d84b50b7e1d3c4ad8f4d14cd12d62b989ed0e0e154c74984b48bab27a42f083b1076a15cc278877110b616742a9855108ce24bc28085d50bca058450a45e5945a176c4a545d58bc215cc1d883b509e221044028a61071e245c4e645bf8aa61d442ce450187620ed42b984f110821efc0e7852303ee0d2425a855113b113be06c937889631d741414467815a119c258892b09de02b42808a530ab202b41d783b51d2617544e3882f030212f2280c3850ada12ac5f8924889df0ebc88a44b188ce13bc749854f0afa1c2425584db0b820ebc1da85bb0b6e16fc1d883b30baa12c425a882f097a12ec0c081bb28721d2c39886b3111a222c3f988710cd2179428083f90c72179c21384252009179e7fb843323bd14061d8850123c23fdc02895708a031404804900727be005cab8450180f657fc28045e5875e0ec42f291d123863fc403d93de8bcb0ebc2dd85b707620fe431c91c31fe210b48e644ef88ce11ec2a7857d075e0ecc27780c708b2207c9e144ef8bca13bc48d45e58a9e15f438483b507661d3c1c79439067e09f2277c54f0afa0ebc1da859b10ae216443185d5106220141a3833f097a05c44a684ef13da177e3a783a689df06042a7857d0e9609f44da446788ce24bc2ef8a5914c213bc4aa454990721b24aa144ef8a9203d433e87d30d920ed41d883b30af613bc41f87731dae11d22a4c5590e92152438380ad076a0ecc4da89c706ea15cc6b7943910c60d1c70645e1815a29322efca610eaa4a644aa45dba69a49248c282272829119e05683b50766073c2bf81a308ce21043b887bf03ee0d24426854f0aae282a2eac3b507661c242be884889630ed41d884b08b9b1d6c54245bd88c64d7a056c0ad13d112d61da83b1096913dea0a94f509ed16d645487ab1f06270c90e45978b0e4ce22a6c6c11c911516046854a815b02b4508448387de4a0c2e2801707b102b649980ac88d30f64b2140ad94c215143ad85b10906162c056856308d216b43a4854c890711dc3848545015a0ed41d98955039e1614241946b2b4e50cc1c1892f0cb6265c2af80d51095120e3ad854488d311a44fe8545015a236c24195a7125d15162cb8a6112aa296438485850e9a15122cbc58b015a158c234867b0b5a1d24247854d88ee0ec41d987371352298478386810b025522056c469015a27f210ac381240a03840f680e9042915261d783b518ce1abc96d40ad8a9a165c23485491b4a241c056875b14c2236c52c87372ab226a44cb86770d1e199c34091fa815b048c1d783b1012e3f2c88a80ad224915362a68597944e11a44fe8513120d15365308709076a0ecc51389550aae073c2c288490f52153449793ed139915361d78557076a0ecc0e78849105e12f40b884bb230a27343578a5889630c7ca6e4483890612c22a4c92f120e147c5134545839e0ed41d9855d2b3e130a056c05100f602b2293c65b0d4a26b2291c57f08ce412cb0a451b8eb203d228cc373276235e2076c39f01d911a6234848b266a11a424583b5076614642c5843b0b624c1c9ec8a6113521d242a6892f0e12160478381cd2a7111a64f483b308d211dc28c851b142212c4497852714c2148c52c88c71b4a0e743a48e791351148e258892f0b160ecc3a68e791d9626a44cb839d1dce148c101452788d227a423b851b142212c4761892e8a47159c1c09205044e07b2234c519120211a452c451f875e0ed428ec55b02fa35cc82e446991b611a428e89e90e9a0e3c5088eb905ea25ea28ec5b10eb22982234c469125e4f644aa451988d2255225ac31f107613c2258c3af07663c2c2af84b084770bec11d4469896a11a45f98a60896b14642d884b50a37122c46d45198eb611a225ac1230b0a0ec41d984b501fe11b441587bf26bd13360e783b5076614b43df81f689870dd4aee44c18ace16aa234c46913d112d6508847d11b511a652c8707039e0ed41c684690b62122c50888db0b0626fc3df8e2688d31d2452c858306ea1c1c0e784af08d20c7a257c7fd2bb90ef642483bc89370e34249c3731e3111a62ae8a1088cf0ed41d881a309e110d62c7955287b702540e443cf8982148c26143c7820203fc5de435b865a0b1c3a34333822a081a04dd20d116a026a198c2cf24b61df218fc3b3076a1d9a18ac51118ce224c45885271046263217fc5650e5904960fe94230189035e06b812485f3014ca3a819085ab162c0e8820285a3074c484854a859f15441dd42b1870a29c2152c37112ed09fe16c814705c109d613480c484e300940c7819501c2549212cc38103dd093e13182e0848f44ac2709142847b55445109584844b1d642c94037862a3cd4112401d803a00da11dc01d130908de00e8990845b007434b4227803a368a048c01d0121088e00e869e833300740cc421b803a18a210bc01d1c35085600e8ed08427007471040ed803a03b2106c01d1d4907f600e88148007007400141d9803a1aea0e8c01d14c5065e00e8a5a82ef00745274115803a0452099c01d0f8904be00e8a348253007436d40eb803a1ba206fc01d1435036600e8a16815f007406f4033803a284a017c01d13dd00b600e89ce805700742f040258066) (q (ReplayFast.packedGroup 6 0x1adc32786e10cea180428a91c6800b25540068707000a296204ec19b12e100360568005001a0dcc1bf89ec801b02b42f085550af20ecc1da81cd099a0c7c42c87f7116200140068e411c262852006c0ad0bc215542bc83b3076a073429687b303c6133418f88590b3e114c4ec84cd015a07341d983b50bc215541de4005831200142508569001a004c2c6809d2b9606a439486bd045a1cfc251812a845b066411184f8835316341a783550e8a571c116409d8b1a12842b4870f0e4a498c362834f06aa08b4ae287448027148c530400d8a46181a002c0ad000a0274006837300250276002838d0025003600280130bc215e426680ad0aaa07341da83b3074e1fec3fe88490f560784002800d0a461d5437f8a33096e3ab2009c5230c3100362f084cd015a155474b8628800b178426680ad0aaa001475a8628800b13341d89131099a0ebc89080ad000a0dcc4f440058bc215e40568555039a15241d983b50a5a201425d80ad0bc215542bc83b3076a07342a4852d0f66078c06381e1068e109c1fc84cd063e21642cf84770f7e062426d80050bc215e426680ad0aaa07342a4831f10b2167c71988ce800b048c0ab85e10af21334009800d000a03dc0fa8fd7037a06a404e44bb899a57721a3c0ad0bc215542bc83b3076a07342a4852d0f6612ec1a38aad0bc227dc2878a0489770e0c1ea95c10c0a1c9a1a3c5e1131e143c4c341898312178425d83468a93133475a44bb8bc215e429184cd015a15540e683b5076612ec29688050f661524b0689f08a931b042b480ad0bc215543aa830d28660d3c1b681e102e2135426986010a721d0c3a2864f025112ee2918a61099a1d5475a41898bc2148c26680ad0aaa18a42de8189095602b42f08555099a18a42bc859d10ae20e438b85230b820ed42dd85b70762550c368889511161ac438c4189815a17842aa84cd0c520d042bc859d10b21eac0f083491062215c41c87170a4617041da85bb0762179414495430da222543cb888b03124fb42a48a32831302b42f085550b820ebc0098005076a16dc0c486b30975179629184cd0b7b291c2a4c7551f19148e50885e10aee13340568555076a0eccadc88591c2500b62b4802d0e49147e2ba85e08a2b49a408f80810ed1133626689e889ef0c447b744cd8e9217843a8874f120e119c2668a610bc202b41da83b1147a273428585232b7e25543d485490fa5133653092b9069e29641868a26898b1b9c36e802a88cf178405685110a3d04ce2df921282571c443a2812b069e04cc2a5865124c50ede337872c867705c44a642c98702039c0f840bf83a207fa056c0ad149a24bc19d80bf05910d1e1a38511076d0d1e47c850b143d0cfe3aa899d0c9e085a05fc0bf067e29641c2830d14c10cfe05f8a59070a51ac3a485770e1228444e689e90aa20d1c70940bf86760cfc05f43b78a0a23fa05fc0bf05930edc48340bf817e1d444f440bf8592241c38b85150a16119c51e8591017e1b8c25084f709f1119e50080bf148d0b262a98707076a0ecc233896113e227540e78579071a2124164446788ce154c38383b5076613340e7857910920c7c3fd87b7098a23b447f85a109ca1b9400044cd91c6142c4a744c58a16130c4f044678aa61c1c4b8819b0aea2554266838d13d10d1e1da83b310ae218c4248805068e245a1dec57907790cfe19d833f147a142c48344358d024bda19fc33b120e1454288833f144d0ede2888a26867f1d2c2bb85530e0e0ed41d9833f039e0e54424876710ae22e43db83b70b3d0cfe19f838f2b66250a19fc4a10ad61d2c2bb85530e2e1c1c1da83b3086a1fec3fe8803116a212445488230e660cfc38e86c90d4a134c0c684671c262512233c4a10b1e2e242cc8dcf01bd10d623380bf137239cc4eb40bf8b1e12842b581d3086a48440f684d103d61b0c1a7835707a6131410180bf01bd10d62c784a1031606342cc8dcf01be00941f584348b33163c250856b03a608049098d9f01be0d749d24467928239cc4a143b78b7a1cd219dc4670bc20edc19d45218702553a280c58f0b7e08042f88d9e876f1d2c38485530aee179219dc33b147a296423385e1125e18f41db89e888af0e3c73943b7871e1d3c2bb8709075e0ed41d983b70a0215442cc885710b2212440f84570cb626b42818f2e8a0314844318805122e26f21dbc38f0e9e05c42bb847b11ea140450289bd06de39cc97b87fb0ffe483445a83f1076e0714364819b08c64d7c5c489448c7b46144974501875e0ed428045f181ba037a233c92f067617c423389e88c530ed41d981cf0af250e2233ca59015a29343a885530aea119a30fd58105ca4c422f8c60714c228f45979585070a51ac2f88e35249118663aa89f08c0f1d5453045f18d7217fc1d783b1133a088c8e1445988fa11622f3c4bb25b22fea2eac47b0b3516fe0868109004914ee179838d1df64a5a280c54f097a20c4968433b8676241a092c4b5073215ac0ff9213035614ec0fe812509dd12d608695ac86770cec4974467876a0ecc2ce85bf10ae0d0419f8848867717842b984b508ce068c19d85d5144e068c4aa819b073207fc2808a588bab0ed41d987070aa61d442ea433b833627744a1934d073227c40ff8709067614044f685530bcb0ed41d985d59d2650e2280c3850a0204ba19dc33b0e9627b22dfc3b50766) (ReplayFast.packedGroup 6 0x1cf477092be892b0e346e9448194e6165424a84812265019e14980670da725c4371858d094213e4042856b13f20e042f2818b04e117961c081ec81bf15e4ab240678526165406f87550922019a06fc2930dc6037c2f284fd0b1a1b4c04292ed1e4d1b4e36984f889fb1b8c2c684fc8bcb0a4c371858d070213f495185e503d207b429886ed89f202140d7865e878f0f1c82745e58b1a1b8c27e81652552163437184fd02ca175c042865f0e66065421680191ed5175e474843889fb1b4c27e40df85261b8c2c68e250bae1bb406f81b325da1792376c72709fd175e1498381269a037c0f482930dc616342ca934d0dda124406f88e107024aa437188e11c4a1ccc323842d0446175c33894e51bdd1cce220804d03291bb606f85e58dda13e2111c4410c8e1b6c111819704ce1792393ce2529ea1da238ec2ed16091c660608448836f06dc0d780248e1b121467e41c5a69a066cac481c485270a4c57082930e1a1c642a88ad48e3315dc2ca8ad50e32200c4118f050b3d1c661c78917158d1c361498acc8bbf0e3c43188050bbd1c2e1c7857704f91bce4658863100a1bc61c789988ddf14c4a3e46ed8a620962374d46129c610f236ecee10ce11316062833d088e131206fc0e101bd1b6e322864700550cce1ce8332862b060418a46d9a9c651fc26745cf8b9e152a06fc0e901bd1b4693894f524811ade026894c8cbf038432f43eb8a9e1ada1ddc30f04110a4e1dd829307d65964358c5511a8d0fae2bc83811a0212142a8859f10ae21649068825115224f464d82630dd60e5c1f5856b261227e40f68271036e03fc222846d07be13fa1f5cccb03a634246338d1b230a1ac41a64293877615e41c083950da21b64250856b261227e412c81ed04e21b6c92886c105260a7c2678a8307d6234c3fd8857059e39cc66d46db872a59642a9855119ba527448b46d98da20eec36296588daf0e5c10446d3870214c4253825903da03a40ca46d187761ed42a88cfc8d8b153c2a88d368d8733fc67b8c67197d0eee35e95b317d60e3c5ed85510776218c4028917178d1af6ad98bce8d77163c1ce9213040606b408a46b78aa234ea35ac57508f601ca115c39304551ace011801703291ac60b382088d5b01349ac46ab8486256233cc17b1e49077668683b503ba159456d875b1a7e11f43558b8f019e3c2c2af87af0f222084708865b24c60e0c33c813b01fe2a145f146ab9a7e1d6cad38da52b0a352c5f1865b0aae0e3471387b7103e53f470846a7870651aa350c39d118d1a7ea6081288d3b1554b2c469b861e4d22345c30f066d197e07480248c7f1a2c686449b8eaa0ebe59786b90d7e065c26442a58eaa530410d9429032e1b84b1a41dd9aa62b6c0ee8d0d093619e41d78c7b1aae34fc2a882a48937126c56d81dd01e2197c1d7945c893707741da9185249256f41da95fd070a0c340ca41dd95b618fc0ee869b1a1a2b6c5c78be3093634fa0eec69b15b61a745948d0b0506338c5c6874906de07740678d3c8d3b1a6c56d83b508fe3434a088b8f1242355a34dcd5315b61a6c686868b08fe355c69f8577071e1544944836f19c9071e04a81c68d372b6c1da847f0eaa35fc7d4466f8cde19b40154697861e0d32345c74f1aad19e633c8c7a8c7f18fc686467985e634322e0c40d084244921d9c38f076515a62b485c08cd7154c2cf883d2b0119a6145829506d5197e32f80d1019e2d7232fcc6f019a2dfa1dac3b51aa919061c68375293a0ea22f8c0cf0999147e36a86ad0be10ed668683b50a3e24cc2e1451f8a3e343456d8d3f10ca31ea2ddc6b5111e16ea314c7132555147e68683b51266170c686851f076a24cc56d86290c7f0bd461c46298c5218f61c7838d17c918a669f837507521fec45a855d1cfa45bc51c8d5717c61974330959513ea185430cc6950c0f1b542f8c8530b75147e1da851f042a343449985c30be22b6a10ac567042917c669f8d57171e033c1c789508bcb0c0c15645c38e9a355a002c0050b85005600280148bc300143b645cb800a1d7a2e0c00510a116f600288668b77001442745b7800a1d822b4c0050ed5147e6868adb076a147c69f8caf0fba31ea2a4c74d10c914b61c6838b1771148e1c082d48a3f2b6c28f83751a7e32bc785838b05da4ec228fcadb0a3e2f8c65788dd1266355a28fcb8f0b162b6c2b3838103de3b041d08d3f195e355c3a683b081af035c732451582f605f466f450f82fa4ba2266c78f0f0112ee0df90ae896f10dc3178e2e894715846bc43b5876a354a233d2571e390ed66aa8d0d0ea22b6c78e8863100a0ed21dec38f0bbd0ed61dc8c3887670e2c65943b1a82620a478343af890a34fa1a3c7ab026b3394adf8b8e824f23bc49a8127026a55da148d237054e172c1888290863f15942e642d58ace543c0f68053045b0e6416a80bd268908ae340847b2a8d078e17280a0835315dc23d8189888a4adc0828681242d060e3ad8da482570e3c1b88f0705ca481a056c553015903d63408e70815b560441e8e12807308aca8f803880271544709400d800a0ddc1d487fd0f5615848b78e7d0f023e0c32680b70306170a002c013000a289c4f48467120d0016002800d036a25c2006c907001a296438384cd015a17842aa81cd076a0ecc28f94390a1628f2006c005099a0ebc1d88755286615a407a87d31c0a)))) (q (q (ReplayFast.packedGroup 6 0x8a401547eb966a14446a847e990b21eac5d88aad16891f8e5b08a9101aa2aea32bc65706d51f7e5b1868117311f762ba8012856b46dc8cc82b520cd1f562428a788f2f0dc41ba8c7484db11fc136477f8efe1e5a3e8c74f2add0d6e1cf835a8f9f1c1c4df47998aaa2522173c2e702461e623c3c47b0f0d1e0e1c08782852711fc149469f8eaa1a7a3c0c5051d391dae2848e748e971d6c4b3472b86c21caa390c06703b913de36f84f68e1b0dcc6c346d58aee234a35ec50b27691ac62b18ccc8d3315fc70f461f87160e3c1c68bbe878b0e2c1c68bbc83530e2c1c78abe81eb0f140d480f50c3e19963a88d448c3f03d41e281a90cca187a33fc067156d19966528d450cbb397495b461fab660f145ed40f5835203d41e2874f0ec6351a07ac3c52b6603d42ba8f0917b6329495b83f7241a351c42b8755257226341a7830d1a6d18663a78d468ad30e2c1c78ca88a5730c445c43cf82f64ba21e2c47b01e906a607a811b88f633f207ac0f503521d3c08d83c5197506a664c811b81ea56cc0d4811b06c2046c3a8874917d21b8c2c685a31a89046e3a7874927aa2fac59a8d47079e1b043539433165e321c32d811b17310f3e2a885790716354430f8511165e5614614874b0b361a9432d81a110b2216c4318cf30fde207c41883f1100a0dbc0c0852b07460f3c18e81c905d20b9497541a999fa1af41e281a91a310f1607a874927a90f0ea768f2b0cba198430c41038c2a1c2440f81cf088a040c33f87670d321b541e188952ace19942de40f5878a03d42b486b10aa23292358c38d0af2167c4318805122e323a2b4c0f52b662ef2292d21d0d2a034e3c08e4101a6032c32e86610ad10f1664c80f58a4a56cc07a86b107ee15445ed40f58fa21494ad9876b01ea2faa1e1c3c5078615a2035c06b03f914963e787d50af20e343b185250e1a167c4318805122e130c64845258ec61f543e7858d0dc61dac2928d39094225c40cd84f907be041439047d5ab662f6cad98bbd0f9e56cc2ba85510b3e218c40287d38f4e2e9a132c26504ce11223e7cc990ec65634ad985750f9d1f46ad98cfd0aea15443e7c59f10ae483495b8bce8f8b2ab46bc8c4e8f6b0b9457e47a785d20eaa3cdc5510d4e2cd430fcb991c1635422ccc917028a316a223c17d198105161b88ec6821b163c25084471b9e04340a284ee8a030dd430f44d1abfa0652223c56b0b1e16640718d9e85a302bc1564047a4920e14168946b00ce011a013c0271e0d0b462c7870f2b0a15b492495bd14de0b4428042e799320b9c630426d88f62b2a0ecc56b099e13440ec80d9088e09b23cccd9d05e6312a35bc04b0d6d1e5e55f810515411e566b6832d065613fa3c7c05107b91e2e37386348f0f15d4a8a47858bee4fc2111d35b04451e0e984865e818b0994062422384461a32035c1af00d51dfe07f8101177d1dee0ec87048ef32c945998b0b28e62b9a3b7c5c522f512e66e49145097244523b6cc0d22491d860eb928c8ebf154c2a88b208e9715e46fd893c8e77424c7ff81bb218d180e1568603054d049e2ca847f024d1c362a98551194d04c621084151fdd019e0338131159a1d243a78ad515c2163470282df0dc62a7455e82930b471114082876e86c31d2c3a787511ab904c61b0870d0262019c3a485950d4e1d2c70282df07d712442d1436180ce1d443a781310e921a9c39d8d5c826304c4af3847f1a0e331c58a8575030214442cd885b07e20f6c610413180ce1d3c39d8cf30aea1d446ae8d471aa20fac23f874902622e640678361166904c61b78575165e5614352865b166a0604288859b10b2216c43187ef103e0fc4402831b1c2207241a1813107451cee0338595092211fc3a48e0505be1cea3a5cd190e96345a393cd070a222c522d1c11d0b45175e3c8885d0759168e82780ff02022eda240c43700a210fa1e3c4a109f2021499c42ed85da0bd46044127823a12441e34067824e2b3403381272c5e12043af85d70ec21c9c42c88630f5620142d195bf02e223cc53d84c314d91d860338127151911b62ba844508f611b2393c5751c262b522ebc7610903019c093875f0e4e1204546962f15b206143b18778890312042eb836f15162a3c63388e711651c9e3b6872700ce049c3af8a8d2c5e2b640c2877994122b823b6c067024e1d7c54685d78bae2b623b5c1052aed1d7e56381278ebe049c3b58555075a21643d5877d2b7e2c3a3b5c067024e2dca3afc127198d1cfe30d8868824f019c39f95b30ebe155409383ad10b21eac78595bf15d91d7e3af965916891d8e2c6875524f11d8625095c88ebf15445c0473f8e7e15541d688590eaf1eac7858cda8e7f019c5b5473d97962f049f68b3e8e7704741e347399a12332c9f68b748e6b5314155404184c60102399cd510d0232b2393c7551c091bb63fd84c28da72f045e58aeb062a2f42321c051278d175ea398ade89fb13f42eb83ff1885175e89384191f8d13f68889117081a3f121dbc3830d7e0eda240ca7f152e2a6ca398a9e8623190c5458a7502f62b12149c47b15a9088e13382ac82c71c44131816280cf0a4c369806709fa0a4a0f4c2ad055601644f5406780ce0a4c0f48595092212040b2858d0702074c95486b3032a175c32f804d07d23c9c9ea822306221c9a0f4c5e50a620e040f482930dc6163437647278e22) (q (ReplayFast.packedGroup 6 0x31ca023c04715ad0eb61de800f04da24dc2aa838f1e2e0eb473b8ac2875b0eb433f45d580ce2a64ad58bac84db16541de806701e2003c5b78acb18ba0334136945c877b003c07a83bd09a31d2416f861903e90ef607a85d903ea003c5c08bdb06130dcc2aa8579071a1e6413e41f5801e33f209dcd79197d011ead58c76802b2d046bc8bc2801f0054007858f01ea10ec149401f86122cd200ac595001e04ec1de801500ce1d2407a849105be07d402380f12042034400f43bd8e923814395437b84ee0c5a09dc00f0276005407a837b0d7629e4ad58ecb15ce56f4599437b80ce2bf209dc13b01ea003c3fc867d282a03dc2ba87f7002504ee23d837b002a003c1de8551243e03dc40b8ae105e603442eb813a877b0dec2a885770b3e218c40284d106e20ef2268c37b0aa215dc2cf8863100a005403384d107722fe2292c49710910dee00a82931a3200541bd8acd059e21743c88de5184113460338ab886f7019c6304015801e163c21d80f4801f00540078aee802b03d400a8525001e0dec3ea806701ea134400a437b81ea00541bd85258e920b7a1bdc00f002a3c2407a837b09a325942a885790b3e2164454866e86f7005407a8965001e005407a8f090ff21a1414885510af2167c42b920d162a16840cd89710ef100560078b35002a003c184c74f162900562bc800f0aa2005403387d50b3e218c402837b162e29f41848afe86f715e42cf806709a100560078b35001e00541bd84d195fa2c541b885de8127024c57e437b801e005442b8ee901e9024e5568ae6802b15e42a88f090b3d003e00a874901ea0b7c00a8749001e019c2ca8093090a1cac0fa80d106f611b6078945c86f70e1492495bd230a51ac26841f5990e1d3c6304093802a003c566874f15c1007e00f87e301aa1d3c543401f956a1d3c55d4015802a003c03380f50b2a024c00f848512ca124433b913701772ec43338be8812700542a880f50af2007c242859f10ae20943fc867d01fe1e1a00fc00f05260054007806701ea16544b28491012500560078015003e121454e401f802a2fac00780670aa215dc2cf8863100a2a745e7801f176100560078293001e02ec07a806715c215442bc80150b3d02ee2bc85510b3e215c90694090aa215e42cf800f00ce2ae41ca8863100a2b34b2f9296812719dc7899136802b0acc242857910ba1e4442c881f10ae2094906855114ba321c2228e2701fe519c23680d1068a07d409c861708b602ec0d0819d01261a0c4418014803f0e3c00f406b94fe035454a400f81ea01ac3a482df00d6003c3a485950e56561459786b90d7e0e14a35870f03a603d41cb955114421a5c52442918702039c17d92370ce20e0413180e70c0503f613180fc80d71f741488863100a2164454806b001e03d41bd95510ec62ec41b883bd17d50dee1bd826f100d0dee5d882b7109d0a460358bce831b06340c581038216043c012406b8af2004c035838d0af2003c07a885710c6483440281f9122e03dc06f8c57252e0bbc60a40df872e074c1c0826301ce0bec148892280d715e4009800f00d655443b183850ada154426d811b01be346442c8857116a48342bc855126ce4d7caca89f5034206744f28d070206318206fc859103e12843609251099e196c1df956680d715e400780f500262164454811b1a2e15e42a8806b072e074c1c0826301ce0bec31492370c06196c514871f01ee0ce406f42b78702098c07382fb13f203f4aab9236850f046c083cd1700d719ac6304011872e15ac90688b52816280c1a982690482036403581f0801f03d4007874905be0044036cbcf0e9e2faa008c0f50e920b7c008806d071a1d3c6438b992baa3102036c74905be34643a482df0b2a1cac2a88c6116e60dec06a8aad0f521ebc3d6920d0fb61fc49b3819b0dd63084663821d02f6529418e834b0d4a0a1c32d86ef0e4900463a482df0b2a1cac2bc80110e9e11ec3cd40118e920b7c2ca872b0d4e15e400885510e4e1752008c5950e561d24353885710b248343d5873926be03dc11d400f801e00443f487dc802315e40368013071a218c40289172c1a0042036c57900262dcc42c87ab155a3182008d5dd06e22d62007c7dd056e03d4091885710b220943d588a910a61cbc16f87f90dc61d5433e80010aea111423d878708d6186c03682b309b616e444b878d020e00440078b450a4a2fa2429c853056e218c402885917d6219c22b8b3c90a72f3c15bc0f50af2214c00986e301ea1fe433e858d10ae218c40282b7071a245cb068b6a856f046c2bc8551056d214e2bc80130aa2214a433c7ab0aa235e46918bc88f330dcc3cc95dc90a7215c42c88631dd22014429838d122e58345b648538f562dd46bc8cca90a32ec44ff8be8909f2f1c5f4831517c121366bc8bc6909735e45568baa908321643ee483b93fe2d7a3f5cd5d0fd6354435a8cf2907303dc115482f9042362a409c5e1102520ae3338d5c903b11ecb1f481b88f639a240cc5791be5205e0338c86902b034459d47f390ae19f43f948118aea496c009480f8d022faa403cbe92b022ec23fbc8570fe720943c343df997a560462642bb991e56fc5b142b7904a48340e7844508d60f7c27c84ff092e066c424834903ed0ad615a82bb20c20adc82f46578cae1122337cafd2b022cca114c0af0cde0ab4155826713d6) (ReplayFast.packedGroup 6 0x7d2056c04700120714056850b035102b65ae80ad17210716023800f004e00240ec81c50aa2221442c87ab121a05cc5568857104a15cc23d86e51c4a19f464287ab2bde2ab445481cd0e0e53b4226899305761d9a0e2c1d9110a21643d58aad06122ec20d4c83b172d011e0048027001e011c0e287550d4e154428585730b3a215c906961510b220c43d59411168a06a45f041c5a82209a2023c00f004e002419d80470aa215cc285859d10b21eac0e240478562098c1cf85730aa2142c2ce8863100a215c9069615104a011c3728e250cfa1e1c1d580f705c61da419582d685770cc423542b18aa215cc285859d10b20dd43d5831b057509a65c7830917c5003e01385510012003c0918485067a0ac40ee85730a16166c42c88a904d2176c63095811a2d0ac6007812305621c821d4c50b22650dee24883478eaa44f219ec00f02460d1c19e8bce868f00240ee433d8aa2142c24285730b36215c9069456859f167442b8825282a111423d80f708e219f47bf40d387ca0f8c069416f82de07f20facb43155a2eba056c5750159003e013800f059e07d4143c755165e561435f86750c9e13220fac1f5001e15cc14342cf801e154400482ce86770d1c42042cf9a1a15cc285859d10b20ade3d587c516e5086628a8b6903022e1a0efc7031fb5071667895bf172d011e2a8850b0ae6167442c87ab008d003e2a8800f04d207142b9850b0b3a215c9068acd2aa2037c15b80f70222360c36941c580122b6c66195511a1e0adc18a8d02801f009c004826903be2b342a885730a16167442d83f10702039c0e28551179e003c64c41df95b632546618219179a176c9df8d0f2bc2077a10cc5790432004a0efc6b51a0506a60e684991fda077c0be833c808f21345a24027804e06a4004812303ba12143f38863100a0ee40238c40835300240138047059e06a42a88d570ae6142c2ce885710b2218c90687ef103e22a4402961515c20cec5f58111137605da19dc33b0aa2313464983df06e2245c9249185088a11ec1d58343018e05c41bd845a86770e2c2cc41a99aae15442b9850b0b3a215c906961503522b8406f811117d506a66ab85510ae6142c2ce8863100a0cec56481a9122d0ceeaa893bf0fd50b3e0238009059d0c6e2b9850b0b3a218c402838b074d0b3e16785510ae6142c2ce88590f560c6a198c3e507c61274069431b99e656fc5cc42cf8aa233a45c988111af1011e0138047059e218c402845705130ee460a4047804e0024023828906362b1c285833106760dc462b433b8aa21c2a198d55106620dcc5b543318aee1544285838f04f90c6e67282898aee115c104c8031046004a09fc6950635011e01385510012011c28588cb10c6201422b8cf10aa21bca023c47b008d041e1b782ef043a4ddc1a58316808f15dc2a887d10b3e39c430a885910c622a4402845713820f0c67340279a32009c00482891a2215440238acd059e21643d587c516e6318400481dd159a0b3c06888591062207c2a88cc7070a384432d89ad24a21a94a738d06808f2b342428106804f0a2400481dd1a22142c1988acd059e216c1f8885d0f221214023802719320ea4610839903a6098c104830f012a0f6c19d82630732031c074865f027e045412082e305ad0ea614485950eba00240ee850b159a12142ca8e3a86831d840ca433185122b345b98331198d009e2858026867b12f41a08a0c85c3060435e42b18a1612142ca849122650a261448d18855b142ca31428984d20024023811b096a15dc686850b004e32640888ed501be06ac63081fd10be492468b426dab0231ea134c1f50ae6142c2a8859d10b21eac5b98d79198d07d60048d0c83b335545c7854118f5011e2a88d0d008e2f3a048c09108d505de1cc921303fe14bc0bb40278aa211ec0134177896a04940d581fd116e055402681ea81eb56f498791848123139c4244047872a0a2200ec6cd0b75003e1c88288801300240078b1e8013003c07a84d101ea0244004806703ea011c00795b3003902460048067008e03d404883850ada0e5c0e982b124923954afe8269069a18a425092512b960c1451440918b2a1d74004806703ea003c182910f0ba630d2004c1f5008e003c07a85d9055a002400ec57512ca024400e838d17ba2f5c4938bc2803b34e43cb801c81231b8c3fc858d094215ac4b8817709f20f1c26792ed07a20c840484009855a03d402381f5001e17641de81d90012351c2bb826d0d8a007613e85111a6d00261c2856d0e1e0e5c0e984a10d8223cc92884f703162884ae586750d46193c0c682e10482002400e81fd098907666a385770b2a1d7433b826d0dd617641de8bdb075a0b8c1d487fb1006483445a88230b424d7caca898d033603dc33e923b0482090c15f8d37241a16840cd84a10daa0cf40ec92710cb20f4ca46877a875b15dc1d684570ff6200c411898d002234da1dec38f071a2f7a1d6c5770bb233745e18ee3131a335400886ec855b03d4023955104c6039c1c082fb055a0a4432780fd0d26074c1cb8325248109b61b8836f18a1011e00780f504da011c1d687490e9e0b7c5c243ad84da0ef400780471512019c5ad853b2b662d02023c00f04da03d402387490e9e0b7c6a34047801e0ef4033826d0b2a03d418485d5073a163c90983ad008e1fe41498491059a440c56a85d785e6))) (q (ReplayFast.packedGroup 6 0x1efc3e7412983ea0fba076c8bf2af10036598800d01da24cc57e8b15163e2cd40948ae7071e2a941778af482531d6c57e81832c7a561457786bf0cea194c09481e3160904a6ad383850e1e46141a683970ec103b600680ed162a2bd4582838b05d255ac3608b0b164a0dbc1d187fb0ffa48343d593ed15ce55640c1812914f22bbc69a8b348253060c577955914f20e0c2b2875b24c619b41db8b1f0b1204a498d85a281db00341c180ed04da2c7c58a8b3515ea29e41c782f516160dbc1d187fb0ffa48343d58f0b15ce085477b8aee84db00343ad82fb001a0e0c2b292630cb600fc39486a52ab2098c573946b16162c9492983070dad09a68e591ed082e4002106d2812656561a0facd7703e908261318397077506165718b11030a2c220fac62b24e20b6a0f8c0cf01ee1332006cb31126600320d3c3810419058e3ac82de826b1b8c112400d801a2cd204dc65f2409003609a800d163e2c545988b3302c629e44328afd07020b54577809b0c81058e5998375071e5564918866e801b2cd409a8b1f162a2cc4573838f001a29e475c809b85ea2bd2006cb15071e2b9c5998135001a2bbc1cc8737268a2c1407b84451e0e1a0429590bc801b04d45998ae70a822bf458a816316562c2c1c7890328de27d4aca86cd03e22c1426187fb241a026c9b3935f034e00320f8cee90dd9058e09a8ae716661de409dc5b50f6e1bac9b3819b0b2d04d659a8b150e9a2cca08dc015001e046a056c015004e003c0048b810e9249e42b88f4d1a7e2f6c0568cda8237199467e40ad8a161554b1c8e69071a046a036c7491e9900de2f98036802b0054013806d0bb601b400a8027001e002409d80ad1a7207c442c88631152201436181630b2210ec6a281350f4e30d2056c047015a216443188a9100a33f40b1c1631a8a154ca7641638412196c1d582e302c6175c78941638b22074c1c08163246e0c3c0fa420999b6245c1c58ca482770ed46a08cd7008e0c5469940ad815a07c2036c00f17b604ec2a78009001e009c00a806d04120e1479086c119ee24e466a4209870a33e45ec8cd7071a15e448b8803104626341868d32828b57f49b481b880db003c0048d3f0276154cac8958d1272337200ac02700da50440078b81001e00242aa814503e2215c42c920d0f5635e400a414599f20c245ec406d801e2e045c18009001e34fc0f888590f5601b209dc009001e34fc0f88857241a2f6cb0a8cfc802b32fcb0a801480db35e466d4027801e351c007813b004e01b40a28209071e142c2bb8cdb08ae0dbc401827d10461b143f38047052508260078cfc838b011c07a8ed4828b003c67e800f17b624e466d413b8e9e33f2013c06d001e009c2aa8b80804f07c442c88630f562014013845719b504d6650876b191104be0078bda815b154c6a2406d801e002469f402782762dba007c009001e1d2401381451e9a02b4004800f004e05143a887490aa204d40368385165e51ac352847b0d3204ba036c00f004e00240a280ad0e921d4403681359aaa2f8cac28b2f0bfe1ae4264867d032e206465740ad8012003c01381450e923d34013800f0e9200240a2874f015a04d2036c55100da2fa2056c47b0aa21a64056413597c615e45c7813519ca1ea490688250b42068426486e508f619f400084451cd237fc23585b905a64d4a0a2c74f0e92165431f872b028a0e14597946b0d4a33cc6a8818108f61af20a2c74f173233cc2858573103504961b783a280db11ec34c4027801e1d24004806d038a051494c83852b0a2cbc092863f28d6196c3529185249205c406385511a0e126401384be838b00245b98d0d0ae6142c663811b1cd10516007874900da1654048cf4d0e5501b65e7806d001e1d240048d0d0a16068c37284c90122000207ec81d155902b65a2850b0ae639a45e340918cfa0242036cd190012003c05680fd0c7e1d2459786a5070a15440368ebd28d61edc6838cc71062539a097cbc705c22f8207ec009001e03f431f8d1900da154475e82b70f6d03f6004800f015a049423d80fc824b142c31f40fdac3218fc03685510346166c614885906720e543d583830e9251ac6848fed16e902b61b0800e8123073c2b98551088a11ec2cd8c2910ae0d244128090808f12d40928109025e13bc06c835101c607f40e8955c804f20bc41a40138d5e539a007c1c50012009c0078047015a05142ed80130aa20822009c59103ba10ec07e8575002620f413641458012009c0078047015a15440a2850b03e2215c9069615050e21420a2c7dd10b222a41368d55093614b448b8c55028a322a07ecc7d028a32c2056c02701fa02b2104c5730a160b3a0fac0e901c2074419940fda82a1b9407b857500261fcc71240ad808e003c0138009038a03f40739249015903f6004859503ba124414983a8815b154407e85730a16167442b920d2c2a07d40568bbc83eb15442b9850b0b3a215c90696150fa503f607e8caf015b0a4434282fb0e220e6c37280df021e1d1c29780ac81fb15d40098857241a03f20f8c5731d5107660a1924883530b9cb0f40fda56e2f8a056c2630702039c07e810b03e201643b08024808f009c05694110012003c0238551171e15cc285859d10ae4834b0a8b44808f02b4023800f004e0024a0881a8838b15d410441a9861215440d4888510b21eac42541a99022) (q (ReplayFast.packedGroup 6 0x2f845e384af89be1e021c8c3950722326a24ec4e503b912363d488a70f8d12163d584ae88f7199c68b4479a19247c427191da88eb4bdc6ab447187160e3c5b2445b8a0a228a22bc50500e5113640a917d1759046e08d8b32880f4b74a9043e582360c521f1c5550aa22b921efc01500122caa1e3c703087d0f0e8f990cb09c647721dec40723bd0eee1798bf8876f431c27691d6875b440c12a91348753474c27690be862b0c5458a4379979e1d445f443619e2649ba1adcb0b001e336a1accc5719b65604678430d861a331a049c093163d0d26285833f8a0a2c92186c33f0e921d441a4830d16150d2666e800f16190cfe00a8b0a867b1d4467843158ea22cca189c01515cd007e013801e861b02b494c8026857f14142cd429b8dbe500a146c38d1c7102463a480908503158428c4267872254b20ffc343294907461bc8707050105be61e8ceb04ce07fc0b782e30142074417d933f190231c46418c5f06f20a320e8c2fd03fe05bc171800d1a260dbc0e887fd11520afc14d8d42857f02846ac429b98ce15746a694cb277e2e52133c1ff02de0b8c050826f267e19dc006875d04ce462410e8ced19b233146778cc9051b1574b034267aa265444a2c909723fe40340dd825121a20cac8d241ff82de028439541e382620c520b7c16f0422078c9a683a103aa1c440ff800d1efe30f47a681b503620cac19087030cd23f6ca0e843f1a560264286833308f234f2108c14b282907fe0b7859108760bf20f1c147282905be00681e3029a02840b781ff05f630f499f86770e061c0437d927909924f5499285390c421a1418986db005634ac2fd8099099e0c3480341ff83c605bc00682fd01ce1c0c9ea833c82df078c0a68711014207fc17d8677267e4c8c74f8c3d1eb60bec0a18711057e0b1c120835b2a1614e41c381e702dd07fe0a682fd05360a3414b8c3d1eb60c9474d96011af507ee82a8461225104c60fd813104d107ee207841b083a3fca0f1c1ff03f61bec38184c927aa4c94108800d03fe1bec38192790ae24f540fd80a105f64cfca889159267e350c6898be71ab224546a981cf071a45fc3f684dd03c50846310800d05fa1a341338211067b2e546a18cb517ce33ac6a9855f1bed09668a08fcf038241f2108c3810592539415741ff83fe003417d80a105c6084412c433b88123f1a12cc6e505c64c9412c8b951a86344c2af8ceb078a146219cd07920d206fc7da42118e920842199d0012b9a10247fa4315ac4a3ffa186c5130a1a352211bc05b07b108ce34a873e83ff0034050933f03f607fc0a58153091a0fe47e79141038206fc83e90a92a260cac7ad831483ff0bf4050933f03f607fc1fc8233046e1fe434382e787e61b2a11bc3f927ea44dc8a58405225108ce050933f061907fe0fd80a1267e34ac0ff9459122a438a0ffc3390e920bf40ff83330ff107fe00681fb088208cc21f931705ce028411b81fe85cf317c67d8cc5183e0874173433985fa1b941cf874106670b340ab4331810a06e218ed37f1cf61b1a18ad0552296438c7e7902721ee4eb42f494f0861b0c3423c8d42861b400c8fa842123dd0b9e86e8fdd08a640bc81982511f610a9e00c9354845302a4053802483f702840fd876f05f60aec3a482e30423084411441ff99da0dd40ff423797ce24e46a9422999da32346628e8f17890846689836f196a08445f341fb814219da087c16525e5042e1868cb4814307ec05082fb04c60e0c11d83970216043c11b82090c5202bc0128229054e013c12192410c42119461e426584ca152a0fdcd1303f600341c782e71a8633ac65a8b950abe1464186c2e9187907ee0fd8d5b28222f9a0fdc00d01420e0c18a8d15192e331467d830d0ec63c841c88d051a16160c352855703460414a738dd103f50c5600680a10706356c18687631aa658543db87ab05ce2e541b98fed1a990c262af8f1685cf554405042e5821656da12dc2ef05ca301a0c4c585031102860508d12846b1d2495340bf873202fa10bd0e5271a4382050c0a11a8507fe5e28e6119c507461d292d3071e32da050cc7f01422e540ff94111ab60e3c0e841ff98fe2e545f3838d03a3575461e40a181422f9c92480dd2b7a176c6ad800d0732011cad981d1038a1a3c6a68d5303fe32d4340850903b20b9c8dc40a1801a0e34198838503a631fc1b882350e925614597946b14421a946758d4d042e06040508cb5072e202c183831505de30f2050c00d071a0cc46ad8c7f05ce028211acd5b0b0a0e3463f837119d624e448b92f7092a354c3fd87fd100219f40cd86eb241a1f643f787d726be03dc184923b187a245411a82ef04b606ec083852706390c261b8830919690cc61c28755061a56145978ceb1a9a288419f86a50aae06047318d5286371424b2e4315a44e0492184c1f304210b9e1728c7e85c320a415842119d060842169c2ef2a810b461cd94aa859f157473e42a5873e1d5415242bba6b61322152c2a50a5e56743a186850d3d0846aee83a707162eea107c20f04221fd212ec82708e10816274847482271d24a9840d98942158c2c588551dce044c35d80d91e0613ba0d9c25d05ca1f820d6d345040a4fe41ac81b3035a0b4215bc7b516290ac62bd844508f2388a148c585039e1c242928ab0850f0bd41d1427d8ac6134a136c0af055507d63578dd683c7) (ReplayFast.packedGroup 6 0x54c466d8ce11b66339215dc00919d6161c5b58749198e1d6c3ac8cf119e60aec670856309422ac424642bb96d60e346518b0a856f3bb466d42ad8eb654aa152c0751cad0a4e3a48f4d1b990a1e683874d1a9d0a0e6978cf504d31d3469842679fae12ec8a4423d8a6e14d434d80ae847717dc423422b8aca1d6c2d4422386e64ec482e40ad8aca02b210dc39f29ed08262bd84990a0e392a102c009172907f67ac936683d31b04a8c943283cb1d345cc418d8aba1c1c2bf81cf088a3c1c45c88bb117a1d9c3b987bd031903562b080d52b02199c22288af116220843d8845d2a7a07920f1c081283900c64228031000106362be82670d0204141024161801212c2098c58311f9049e7e9914f081a44b208dc1e30262046c13484132399046e20f8ace81bf002414140d1801231fa056c75b043502760048d5881270024675407f801230f2039c74d17d5019e0048be6808b002456e4027801232d200fc0091a9900560048d5a801f344c004c009004e005409184dd162a003c00f8551163d007e2bb801f0b3e218c4028b0b071e03f457a401580e629e2007cb3500130d6c00f8015008a00244ab800e808b011458a801f14f201fc78e4045803e011400f85951e1e0dec5994009803e011458a800f003e002453c871d24ae019cad981dc80cf007c2aa857309ba167a004c00915cd003e00f8045162a007c007855314f25964577400f80122c540688be9003e2b7c34e8b968013007c022801f002a019c056800f0012007c57e8865163d019e056800900ce29e439080670aa615cc00f84dd0b3e01fe431880507722bd2033c01f0029002600485db0235002600480ad003e019c06f807f153a119c1798bb080ff007c0568579013a024c787807e813b0dbc49c8495013a0772033c0ad003e019c0ee80150ae6037c577801f0526154c26240df801205840568be915be007c2668d44801300240ee8573015a007c14980d11a72167c42b920d01be12bc5f08ef715b1037e69c801f097a596456f40d18b2a1244149801f068d02b600f8514812729e41798afc81230b240c680de80e7011400fc073003e0c345e34073803e02b404880730525024604881f3003e024c0688b6b0936049a068c01f01a2336c1c684930121034600f8093012207cc0f48cbf054a126c62780d100e61654137846c8123007c0398ac6803f024400f41e183022e2a048c3e500e61d242ca81e105be0a9424d81dd01e20a4c2488091204207d69438b81019a31ca048c57300e61d2455c8a8d15aa372c048865b0a0a50cc56c41e18e923d340f0812780e6049a0f0c7491e9a01cc54e857900e6078455e83e50e924adc906885703ea1c843538ad90d8a0a4c15f41f5957a4adc90687fb07160dbc0d483a283c307843a48f4d03d311fc039859507d507860398acc83b3138400041c580ee06e2007ca79001e2b5207ec36f050d034e991951303d501ce00480731a7e003c595407380e6007a056d647198d01ce039835a81270cf466340918aaa03f2039c0d30aaa02443a480730ae6071415280ad163e0f8c57e80931b961eac32d885928660cfc2cd41c581a61d2418a95bf02f61eb41f88f4d055a0de2069c07303b1024604880730e9207140ec801f2822132433e835b078a15540698b052c722ef2069c0ad01a6206458f41d9815a2b9a0e2c073015a2c52048c0730b2a07142aa831503b232e40488cf083b315542ca87511932331c048cdf701220de20e2cb730ea22e5a0c2c3d11c5d05de0c2844702eb05ec0c08b70825f12640fa4111a7ea4a0c06ec08102a901ce00f83e500e61d2411e874905765612069c12f15dd02fe35785e680e7007c1f28749075d011600a8b15002a2c2c00a8b1f002a0f8c2a884e9002a2bbc1ad80d3008a10ec2978bf50ae207140238072808b005458a80150a22034c1b780bf0b224d342ed83a11ee601142ba83e3160a0e2c94482e303d20ada05fc0150a22034c06e80bf07be0054022836f0ae62c141c582b724e6011c1a440bf81a602fc0bb40dd802a144406993bf044605da069c01515de005406e8b0b002a2c54069801502222c7c189801515fa1504a088b328223034c1898015163e005459a8afd071e0b4c57a40d386de04441048009002a24a433e8ae70aea0f8c11d859f10ae216441287ab115207840ba8b1f1656240c599844508d6487435480d281bb00542888015162a082400a857507c62b9c00a8b050b3e0e2c1bb4073802a0f8c00480dd002a0f8c0048b25165614140398b3281bb07f458e40bfa49256f40ec80dd017d088e1718009002a1484aa88bf502e2088c1d9852f045603dc1cc921287672c4c5968b2307661e4a111cb1b16422c3c2b4879283d3176c290816503d23dfa0fec0151636115c59041e983fa14841c082230ede07a20bbc015163e2cd40bb8839160901ce039885f15f108ae292845b164e08ac5814525960e08ac59b4515802a2c52288c30d15d1142e4078bbc89f332b47838d5086ef0ddcb1b44f78d023262274c579098b0dbc26244e786ee4f821afc35f276d137e2c18dea834f162c0d340138ab2004a26ecf0f00190f8e784800c87230e341c84209815a0f8a0ebc1d7041101060ea8040808b1d7c0064037808a00da16cd23f05b1134681a8279206113362a89658898b3b8c2cf44bf84aa094c80044bd97d2))))) (q (q (q (ReplayFast.packedGroup 6 0x37b400e40d1859207a40688b8083d30b240f482091e623512156c56509420ab2104c00d0592007471489331a8d07a610481e886f3128c00e420985921d643ad8d47041235120f4c00d07ca351c1c781e9088d08261f5800c83d334fc006812b008a00740f48c73019a0bcc1d041e98592007400686a72ad634dc35285091e85060e164874d03063512095c2c907ca351c0f48bdb0e6e32941048b811b4a55643a4812b18e508261f28d47059207a45ed8737194a1a043478379091634742c0800d06e6450c289850d1a6e34fc2b1811325ed07a616483790916347400682091a6e144c0f48b8102fa41743d683f11bb630d20f4c2091a6e0f946a382c906f2122c0f48d3f001a159c75d81131a8a249c00e420987ca351c1648379091607a469f84a10b0e0e3c104874915621fec48b801c84130f946a382c906f2122c0f4958b1a7d07a668e8581001a0b240d1961507c214343dc846d0ee2351410484f10aca34dc24b875b03d10de61f28d47001a0b2422e8563260e2f6c23f84c1170208ac6a2837908da3af469f447f8592158c00685390b0e34fcb0a87b70fb21fbc2368d450eb61a9c360943318e6134c32d801d02e2041c61a446da41a11ae3fd84678e9a130a22ec00d059234dc22e85870b1634fc5ed83df003911761f28d47059213045c0800d059208ac223cd4507d738a400e43e592660b221d0c3730cf107860f0801c84bb028404e41a78eb651aa076c38f01d901160d38adf008a1d6c02281a715be15941f28a851539069e02281a70e9216c402283e5153a2b340d3874d15c21d247618a8d039a2b544d98adb0b1654ac56c8499282a03dc1d087450cfa11dc2bd84451dd609720d3c04507ca2a741f587fd115200746338ad9088e2a342b18399034e2ae455980d32cbe116e18294f2888f0fac3fe801d0f56128c53c43eb808a111c3788acc87cb29e400e804507ca2b7c1f58adb159a24e43a6844687d70fac56644578942129c0ca43eb808a161c1f28adf003a0e341f58917124e1fec56c84a11562111e4998ae087d71d243a683ea87cb0074566836f088e2b6c14683e50706597a223cf3100890fae9ea8ae087cb2b3400e893907be1d24a358ad887c7158478b413bab821cd207ac58b123103462b38eba814731ec07a8bb101a22bf463083990b16007409d8da527b2060c909874908ee321407b876b18f2011c55c8bf905ea028a07ac0f502772bf409d801c81eb318463d8afd01a203d44998c8681eb0f8c63c80f507bf14241ef43e381a2569c642874d127203d2156c54d0e9504ee5af82ad01a22ec41f185632b06321c1ca813b18f658e42af8c728277158cac18c872b163aec3a4813b19090f8e5af80d1055a2ec40bd819318f241e49f685090a261ea463d8c6b241a24cc3758c8726ce066c9bd83390dde10ac99342ad81a20ab45af8c730abe0f941f195b318f50f962c5817b0ac654acac1874918c2282464343e38a1231e2156cb5f02f641e40c980d10b16158c1569583190e31847148c8487bf060446443b38b8a4b7a1d7cc871056351a05dc0bb17b50d6e23e82c885c3449c230905285ab1d2406f804485771dbc9f54027a56e009a15bc41306b506ce230912a822f16242d985aa81273f0c09190eb08ca092486b940528c2045ca8d401d812606cc6788565003a17345e341b3812600745e3858b057633940d98563056e2b1c39b9307191e54acac1848b19b61d24679868119a60b8478342b7812624cc67981b3003a2f1c2c58cc7071e0f7c5b5952b0e920ada0d9c2bb19ca0ebc679857d003a2f1c04983b3198e1d341cc82d5268a0e0407b8c5707c62b1c39b81b3191d0f8e1d983df812600745e383af19e6331c16a838118ae152466d43b399c22c2c15d8ce50a122dac0c9856e875f00745e380930eb23d3215dc01d2b662f1a158c5631c91007607a8b6b0126331c1c682b1057633943ad8cf1003a3384585837b8afe068c287401d81260ac43ad8cf10eb233cc07a82bb19ca15fc3a48cc7071a2dac4e484ab1616068c3f68ef30f6e1ef445488bd1c824874abc864d0d2a17ac00e42b185622b1c66380f516d60dec3ab87b686f70ac45638ef7198d0de63a6813a8563331c1c680f516d6024c585837919ca15fc0d187ed0f6e1eec3dc87ab0ee61dc482e8ce10ac616c42d6848b0b12334c66d8cf307c2143415884f30e6245221bccb0b16d6024cac58ce1032605f404985b120f2122c2898cd280130024a32410b8012042a12dc00904b505be004816e81430024050400d801200321bbc00919a10d6e004933686b3002448a4349801231221a3c0090ea50cfe0048488867b002428b431580123492189c0091aa50c360048b3085bf00245fb42c98012350a15fc0091a590a260048d2a81eb002416f8ceb0ace54c416f82bf19e62c2c67281a30512331c3a68cf1070a51ac670850901ea4292144ccc7057e33cc58583950fda48343fd82c905122b1a16fc00919d61d241648ac7198e1d6c6788e5d1ded0b2666382bf19e61c2458582df061a3394164874d19e20e14a358cdb1b663382186c0091c1233aa16fc00919d6159c5fa82bf19e61d243ad8cf1059233942c38cdb06b2157445382d3888a0a42164c00919d6159c5fa8c5706e2398458542bf801233ac5f9800919d6331c2c48b0b0ace33c438387592a56) (q (ReplayFast.packedGroup 6 0x1c0c20a8fcc815b0bec006802f01b6049c01685b102a6122c0a5891d0aca0e0c0569263115a189414c8d6d1eb5052e06c85b102a60544245891d01323ebc7e28fcb08aa10547e782bb1f99049e017867d0b120b4206dc02f05f6036c33e851b00c1036e01782fb01b6158cac1806081b70bec0178061005e19f4006955905f60b8c09a82250dc202b413d40b7878a0dcc1d187fb0ffa48343d5905d17c24adc65640618c5a302201bc02d01ae0362018c44f01b100be017803108ee4cd2018c02f0e2200b417d80312236444c73d815309164e347e29117006e30b42109114806f3a1c12b825121b2049c8764031805e4cd406c8037091600bc108871105f639ec0a9812302a2052c03080b7006230b412b825101b6405c6dd9019024f0a2c14a832481b7122c2258bd509be327a018c2fb1cf64e340a5815102a63ebc7d9803108aa3f3c14c95071eb630b205bc419082a3f2a030d38d1f9a40948298061082e44fa030d38d1f9a0184137803108aa452c14c9507042e3d6c9754037805e0bec091913902a605440a5848b04223f448149057006e105c8a1403780c209bc018845522aa0a6487292eb0492095c87c898b229900c664e810517a500be06c803705f61a3c0179139089e11448aa829f205100be006802f006200dc29f853d05f61a3c0a89029028611541909155064e0a3a018c03705f61a3c1378153006244e202ec1b320ad00de17d868f005a446a018c123006100be017802d05f61a3c88d800d2ab209bc091803722720174018c14d028e00c202ec2fb0d1e5564006802d005e00dc88d91391fa2104c33d85b122861bfc381915d08825a5a01bc68f02a6052c7e893572286070483f9321032612b4a9586ff2c8500c681490570086114405b80db0f1220349ee914d289e06ca017c2fb0d1e00340178153028500be17d868f005a446c0069139215616c4062867b0286450c0a686ff0df226bc814915d000211442599608805b0034aac82fb00ba00b42d880c5006e05c402d802f0b5619ec2d9810f29a20f5c9b685c51cf617ec1fc8245031a00c437c89af000249a409390e4831b00b499a4031818a16c40c1850b0df226bc934891f108a2322017c03700b600b42d8874900ba0034aac82fb05c614f429f85890b0e37140188861005e050c285891f07221fb490687fb0756060e27b8d188287450c7e881bf215500be0178327270500c62c3822f00ba00dc600808b05f637142c4857100b605c401685b1001a556428186f9031e008c9c283f9000200c4855912b04664572018c50b123e0e44018925e824f42ac895914d21f2092c43540c58a6251c201bc12715ee050c17d802d0b621d643ad94e3024e05340f48147018a0144045805d001a556417186f9006e060ca3c832b036e109c114816d03361a3c2d88749000239ac733818d1c9208243cf87a107e222d43d587ff07561ce439e84f72b290636347856304120fc43ff83ab031a345a104c1c30432118c123418380a2082429885630305082602885ab0a72134c0c1d40104520f5a01bc5b10e921d643ad868f0df2014401b861f07561ffc1f88209030608bc37c8c112afe211422d8c3b0502304a104c08b033651e40e182290bba05b41584143805a0ca2093c02d001a556417d826f037616c4a7186ff0eb21c0c195868f1eb6049c2ee85632ae9049e83f908120de41ec7da906d0c1a257a01bcba117fa0fdc612402d89164a540a88153001a556401b81bb0a06016c3b29517098e0f642b185c50b8e17ec01687490b4a023410482af06aa152c0c78029089100b62b185ad005a1624382832d1eb6373413340378916054c02e800d2ab20bec0a183d90c0a17ec2e283d7252a4c8475f84ab047a57941978f5b000230b40938695006e170419d8fca806f438401b907a847b158c2508e4882874a54171801700b612b43ca832f04ca0f5404785c50c0a1c1405692810e923d6c2ee83a120ea3ed4206907a80bb01740a5935680bb162caac805d0cf608f402d810f25364fe40a18202847b162c2d885ab0eb61d2417d93350d1e19ec02e81d5001a556425a839904064d1411e832b0642051c1bd829d06710dee30083388287050c1bd405d8c1201742d9930688db46548ce84ed2171117689f845d23d21394861445d89c2138c867437b869e3c3213dc45d16962e8460d8c1d1a2e09ec1bd445d88b60dcc5d3828d1871116e5a98b571672111e1ba828c87432d345d18c17185e0e341d0433982d609642ee901320fe41dc4d2906c83770ce422381bb03824292223cfcb037a3ee221acd6d2c5610fa1f2cf5b1b9901ce0398be887430dd476d42ff8c0a0bfa179c5bf27f1063606c8bcf1a1a34640c68c98853b0a7436e426584ca58ea164c6ff2a55099637f958a84130d9413241e98a664ffa0c1c6ef264d036667e80d1803a060c65280d11a7e0b241b789331a8e15f406c843483070f946a3812b008a07a45c082c903062f6c3508d45003a37b469b821518e60bcc61a803908b5060e1f28d4701b2034469f800d1272007206cc0d11a7e07a45c0800d05921d340c18d4517b6569c00e83df1a6d03460688d4705921d6406893d51a8d034606881e917020b241c7820917b6060c06c801d194a258c48b420981a21284164858703d22e04ad38d450e9a3b3426140d19a6e03446a283e51a8e) (ReplayFast.packedGroup 6 0xe0c39482090916094405b95590e0206cc10c850d0ed90826050825d02da0e0c2458251029e08f4016820909aa1c8c05a82aa84a30144128428380ee4d5c0dc4209a4c616b410f942e82db0284104956a82d305a40b6810a841302841c181a7047a028412e848b07060824aac82830b0e02dc38084fd25065434145d36d02150a263ad80a08507028411e8eb6818329bc22480c102a9040e00d8023016102be01680af0206056a134c73b04d206f40e08fbc8503142c0d1891e84f700a4011812084d3424c83581bf1f6d046e08d8441016d0976acd80a084a34f1c17f83d884971594004422ba62e4e8c16b420587c202da094c39d24fe092c094932b1f21026604c80b6805f10fc01780b6838f0214a0e41c389fa02da0d8c3c1016d065e067944082df521ca5140b7816e33d20b0c4a12731052e4998008825737e400440b7801224cc05b8d30824f568400440b7816e01140938c6b02561d344328d1c824f049c669412b829634ba093c14b02c204ac5ea838f122e1fec9069409024d058639782828257052c3978283029634bc004838f0a462de42b08f171631049e05b804481a30b0c91d40b78012049c05b8bd5001204ac22280d10b0e1cbc69782830aba0a4423540b7801202dc58c40d1801a03445ea8009016f049c0048737193e04ac3978d2f050614047838c6b016e22e4aac87ab1f062de2068c0d11631052e093800881a30344616410d821a4ca2093c00d0186007418f8d211e622f541ef8d2681a30344093800881a30e540b78161029603443ad8b7906e658346518e610ffa347c66787d90fde50ccab9817b0cb6041c634416f86ea398418a80d116f238a466741619a520afc73080d116f5052e18a893906ed049e3978127050655cc693801d07be3482068c14b03ba03441b792330519052eaac812798d60dc4177828d1a4d034656083950fda48343fd846701a234ba05bc2690b1610ec0b8837518d602dcaac802d074e2de43fe817d1d9e1c3469092951c0d02b61ea95c1015901ae226806b153104567f384e51f7503369438b7d019a31b2085c1bb001903f65498aaf154e0f7c55440dfa0ee113c83940d18246034400e80fd2b4e003469083df01bd03f600e836f071a3c645bc40df83ba123c0a540c38eb61b04a1986b12a2e54d2056c6bf00150276993800881230314004407f8b560022036c5870011019e99a8008808f1cdc0044027815602cc03d8436803f066c0da831b076900562c284948023030c1b54009804e0054007838f00220c34023804505aa037c37c801d00fe0dbc07e80950ffe0fc4004820502f656cc00087a5093a070a004c00f061a011c022807f05ea025416a80110012487c07b835b0ee900260138047008a058406f86ff135a0e14007830d002a0e3c03f801d01fa1ffc1f8809506de1be438782d5002207540ee857d04564bdc00f867d14d60024033826313f2075c08a950a80cf003c022807f05ea0c141ac91731fb242c435b945a8013011c0078027002a00740ee836f05aa15f400492f6808f0c34008800f004e0054050825d0e5600747148205008e56cc00f876b06250046186800f004e01b402280a10e56097403384c30ff648341ba80151cc20c4c00e816f1c5237b41028011003d01b6013801500ce1614007812305aa01fc17a88fc804f003c013804501be1d2400e836f00da526c033406da69a0c340138045003a0cac190832f0336037c3a4839b0eaa1c0c37f809d00fe249c04a82f50772007c7aa87fb0ffe4fdc102920d07e215ac0e381c302e2484426a84d3076a538c29c96150a1a52ac033828903620f441e980ab032e0c0c7ca402784ba0dd4013806700da066c197830d003a02449ea87490b061252048c07f04ba0dd41c683130afe24e414683df079e1d2408582ef003e0814992809080db0c3400e802700ce0e3412e837500da1d249ea86e50626160c992807f03460a341ef83cf02160bbc00f820501230244051406d86ea3984493831312e2007a013d34d061a01b412e8375033606d4189801d0ed601fc00f8047040a158425183e3299605ec7aa87ad0686094c9eb40118022009a01bc44508b100be01780ad006e049c7fb424ba4fe4a02123c3d907ae181435842458ac650bca95423d8aca0282119c0d917f2199c61f422b830214241ed421788a24f749fd833e82ef085c234417582ee05d45b34217ac86016cb1d41e1803a05ec0f04211a072478422a91c2836706cc843908f082a42320d9c1b3212a0ff484541b3881206ca104c3d52b822c020d9c3ff211106369e085ac8297161c1154127815a101480240dba1ba465c7158fe0815b00bc01b841b08063fe201bc41f083a0ef2017c3332b9a108420591d8805b05bc017867d006e146c01b858b005e0034aac82fb05c6060c05b802d2a561f7c1118732805b036417d802f0306003405b802d015902de1c5838f197502b617d818305c61d241d587fd11521eac3fd88b50eb655640568d5d0aba3cac5cc86a5121a328c0b884d509f102b617d81832ab20b8ca9d855d0d022d8c28c801c806f00bc006955905f60b8c09381830a1602b43a483ab0ff64834b0a891f0b0e00dc2458919018a2ac405b8b98806f0bec006802f01b6049c056875b005a247404c814b031a053401b876f05760b9a0c6c7030235052e0a98fc51f96))) (q (ReplayFast.packedGroup 6 0x1f6c1b98207005a00241e681070916557c5da412f8ab600342848207005a0b8c15b801d0a3204bc0a98343176608742734153801a1424103812f175102962ad800d001215943ad800b24c61a941b69599106e1ecc7f6403989b60034103802d00120b8c09580a500720c940a9816318c6061404c8bcf039205ec00e41c983921e841f887ab0ffe3e0c1d1838f17d906165d08b9f1752373470e41638eb650ca0a9c00d09b6029401c8325040a002401680c307660fbc89240c5801200b406186768073002424580c52b3600e2062c5c50c8e061201cc009091600e402ac329001100e6016800909160ac402a80390cee09ac0f4865880ab00242458ec8807300b433980390562081c14d802b0db603ac12187050c6a08bc02a40a5825648fc00481db014a122c15882c705820b2c166802d0072158c2d885ab03d21d6c29e853f070e491c1b580c5029a029c0548275061e0092062c02d040e00243ad805581762e9c3818054814b0ac41638009005a00e409584db001a0c949ed923f2a5203140a980a51fb6030c1198234818b00240178163018a0e44a0d42b7840e2f3a149c1c3278e08d611a8293062a0c7480342939ff60bbc8f040ad818602b211ad00b23ee0c6c8f3422b8e06046a008c0110a95081e02382b0836b4c9c05141978b8e11220c0c02d02ff318423d80d882730dcc1b88b5e826f2f840be8181167904a67e583151f8d03ee7e6833b1f95025e04b8fca81f30e9c2d383bd076903ce37586ee80830104079911705f6449a079c33906264442020d12322260bfc89a403784c60e5c1a04005800a05fc2f04035826e0ada019c39704c63f7a00fc2f100660bd4004816d042a2dcc01982f5001205b4171801f006a345c2b28041070603e201ac65b01b20074206877c803f100401a89690f5e1e441bf871700660254004858b0732048c00f820701b20bb42024033801200d40b682e300660bc410a8b4b01e6308c01b8c0a81e708545a5856500820e0c60593ed0f5e208407980f985ce1cb2079c3ff183100ce178800902da08542008035095617745aa801d0ab600dc61f8565008200cc1c183071882494c11a8a08806f1c5c1499472806b102417a800f07c610040b682f104c6162c20482e3006a04a401b81b52aa500de091809503ba0c9409180b31f9500d6ad982e302da102c1788409012a158c13187070b160bd41cc81d502460774115857b13ca100c0e68561006a03e42d4874901b2033c7c3844501e61ea43d787b31092196c41088b3092e230c01b921d0a960efc352848681f315840e682150e0e162c1cc847701b2033c7c384450f521ebc42487911042125c09c803701ee0efc1039321283500d62b081cd0af61c1c0918035081e11dc06c80cf1f0e11143d487af10921e44410849f0272065c01b80fb01f219844098358881f0f4c00b85630b52120421c84d90dfa1352205c2f108120bd42058d16881b548c0cb440baae60f8a204c00908120bc41f19573187d1026004816d126610041788215184231041f58b54880b03dc23e813888070bc410a8b72876f11e41db84e509c24302200caf505ea2c521ffc65b032d0cee19d8fc487fb1c0c01743fb9f8e0bf47e242ed819e03620b6c12305da05b21fccfc709c23f2a1ddce6f01450bc61dd82f505e231821ddc3bb18410f8e68382f5186d0f8638086b100110cfe416833e822f045c00443df891600221dad117076a44fa1edd3f51aee05721bec37d043a0604357877700250dee09a8d5d0b0a002468b838d0dd6165c0cd81f7241a1fec00e80090ac6345c089891685a30b44686428f86f60a3a013c027023504b686e93cb1f7e04b482243cd853a026471b43cb86fe0df45af437b86f62d448fe43c5908612e21e0c6f90b590e761ce9127227e0bf488b43bd877a0ce419d9132877b44541749112876b0afc89a43a997321d345cb43a7a292448419d915287430814892439d873a0c5419d9110873b449417f9114873744fc27290a6872301441eb83858ac6522a1bdc4e309c2434a1bbc3a923850dbe0398bce82db30840b6804486bf1be4000409f87f2027a1adc3f90c710cfe1fc833e86b30fe41e6435187f20f2a19ec3f9067902de20b80b68693106405b433b882a02da19cc411016d0cce20e80b6864b143405b431f8a0e02da18ec40d016d0c6e20580b6862b102405b4313880a02da186c403016d0c0e20080b685ff0ffc05b42fd87fa02da17dc3fb016d0bbe21080b685d7107c05b42e9883602da05fc557017d08ae93f822a842f104410b415182a24d0209dd4db02750ab6ad382ac856f00f415b42e786a20d7a0d6c02d03590b7e2b39333009a22da16ad3f52c66046a168c5c31aa90b0e2fd823682c7040c9f141358012058c09a87590dc6562ca989335031a1bbc04292910e0a3cc418e42bf881e02da13dc4730a5211ba12dc25b06920ba416f4191854e09ec0c842b185fa00b4181429d8a2602da14ccfcd226a04b482942958b620022147d1eb23ca431427f849c83fb0ebc0fe80ba84a3195c2a5410181fe04045ce418d8b0e063204bc097016d08f62d99326843300240d9c633010e161c934416d85ea0bac64c40a181420974245816d03663cc49fa41b381420e0c0d380a1036655640c941b381423cc40d9420985d232b20d9c0a104ba00340b6823d0512) (q (ReplayFast.packedGroup 6 0xb0a071c00929c6074c131839707020dac1918321033e038c300884729260a7c90240e38012098c1c081d306460e5c1b583210b2e0c1ca71850302e218a4aac82af025a1c0c07180b3027e120c017413f8012556424740e3a9c60e0413182af025a0f44071802a825b002438294b50b61038e00483d129c60e0413182af055255642cb81dd0e06038ca5e8f3e81c700243a4864b05c6165c0ee94e304de07a470182cd1e7e0af40008045053204b4105860f0bd205ac6108f51075621c43fe92930b7a1fbc09f80e2833f0024aac859703ba0e042e283d90ede37bc3c183ed1e7d03a60749204833b18ac06ed281000a01ec06e419780ee055200ac74d06ea00520cac0172301015e002805100ad062e00c8017009613ba0c2c0cf202906061978d6882f718043c74175894e13ea0b1c1e516e5055e3b283d9032e132a064c0c902ae3db41778d9282af0ccc1748d98819303246ca415385b625fc9658c0880af015c0af412f895a4292075c38b1c29026604c8fbf1f9a09547e140e784c61b4416b40e38bd20882008c01104a1028e075833680eb011c604400f801a003c004812300ea007c1cc8523118e054a007c0a3001e038c004400f801e028c07380e92b7a058a073c009045a028a007c0450146039c02380e304b6003a071c0e30459028e0518009240a04bc0ab8009240a028c9248163860a0d820abc009240a028c03a9249001a007c0a9c3050cee05367e19109012a08ca051c009249255642b3867701a656cc0028e6f2ab2028a0a3c56706ba0d5c10981ec825f0bc402241079b4a002203ac07500ee23a47ae933280eb162c9fc820300ea0d3c7b240ed9dfa521c0dc40138c421924a9493a70df6004a068c00502bd027e01d8253013d01ce0398fcb222a0c0c892407387f602dc18d9110807b1cc43bf402d8e92169c2a240138b26086c73d4005807a04ac103801300e60014097863d01a20b8c5c78aa501b100160398013005a31ec083803d00e6004c0a3803d025600740398207025e004c31e80ed000a2f8a076c0730026355a002c1cf05c604bc1d587fd0fde1fec45a920d005a041c62c8013001a1c242c280ed26ce5654107819d034218540a681530c9a198c00287f50616181a002c34b04be09cc18c8005062d054e45481d10e36098434a851e829b01cc0098d54828f04ac16840d180e6004c0168c7a807b004c06880091266004c0398d4b00e6081c009863d007a00341718223171d04be00980d180e6343201ec073002634340048013005a01cc2b39583007a122c2d884c10e921d6c2b88c5901a219f423a40d1801200f424584c1056204bc0a385710a7a16c43ad874900e6081c2b39583002618f40e9800d005a0b8c0698c5907561fec906814d02ae038c5f18495033606ec37c819503ce059c068414d81ee0b140fc816b1749051e004848b028e0534a87834f06a609fc0d98ef9026f118c791412f807a002424584c10ae216c43ad8749002600b403985672b06316423a403d802601cc6a5800d053a00f47e58099187102962e2819700424a02039c009014a01cc2b3811280e701cc0528749018a341c1038bcf026a34641ca858502c6345c006800916e605f4974819b01e6044a052c13500e634640168c61040e2f3c0b18d170012161c06c84450aba560414888a680e7058c09a80090b0e081c01682e300e6159c08980d918b202945f48d5d2ba211143fd829106f6155c6a740a5825e2fac1d7838d014904be06c855d18b20e3c1d280a50ff60b4c05d407382c604d409783a9026a081c097816300e61d24062800d02a604da0b1cf310011054e1c68749018a04d400682e30e9a088c6a84137871a0b8c1118d4e825f04bc00682e301b2157ca65801c825f00b409c8207026a00242c382e3168a2e640e795d10e1216143fd88051562125c2508b8b0f3a0362064cf6905d63de2062d58b001100f6004814d02060b7a01cc45301b1004e171800d0072002401680c5007a111c0d180130ace034c064812b003a060409b812f02a6373410e8c6082a7002426d800d040e45048ad90a9064a122c0a9814d18024cca0a9c25903160cc41e34137a1c604be01686768193007401682e3001a00e4062803d1a0e00340c083c880270b8c016800d0072031401e83cb01920a340098b5f16ce2d2c1be8b70802700340ba81a30afe00249748f83072a1eb40978833002624cc68440c985c600b40068039018a00f41e5828d05c600b40068039018a00f40d1857f0256003401680c9025e30946328b75043a15840ff83ce81930e545b983cf00390316004875b019250cc6f180c4819300e409b83950192041c00681a30afe058c284815282c705d470741538192341a09bc0090aca560c0648d18825f00244998cca8193041c01c800d005a0b8c09c828c807b345c62c828c807300e401e80c9040e2fa4083c0090eb6563c92440c9840e2d1201ec717040e00b417182b7017600f41c7874d014b0b3c06c403d805a081c38b80bb001a00745f583c902562f8201cc207179e081c01c8be1025e076c0068137003a00242ad800d20ba1eb41f887af0fb6142424c851d06e6029432d85650e2e081c01682e30a3237d4a658e37068a0d0c1c7819f034a00f4273820b020e2e6c14280c90b9623041a341078ab600341718519071e41743d687f10f5e) (ReplayFast.packedGroup 6 0x640ca928e8033072c24181b30e920234250806d028e03242a580a507b208dc00b80188397023c1ea887907ae17140e5802e818f05c424182d48027031c00941e3878a32b200cc14703c6032400c85ce83e7036423e804482c301b40b0413182622e9a0b0c14702c107be381829483d3001418241e7800a09b2009d115224a0bec899400980260022016c02d001106d60da800881f303e400440ad815a00220f2c2650011078e1c2800883bf0b7c00441db850600220ebc27d00110756ab48008831b0634004417782ee00220d3c1a7001107461568008839f130400441c985e600220e1c23d001106f610d80088373368400441b7844a0022005c00b001106ce2d78008835b35a400441a59dce00220d0d6430011067eb1e80088337569c0044187aad600220c0d50f001105f69a2800882f354c40044175aab200220b9d333001105c6994800882d716cc00441478ac6002209fc589001104be2c58008825b1d6c00441158eb20022089c5ad0011043e2d28008821b159c00440cb81ea4faa063c0c722460bf488940c7861a0afc88840c38186448c174912681870c3418a913480d3043400480c306e637e4034890d0f521eac087920d0ffa3af416895dc80d3002406183731bf20e340028171022657743fd858312a2031c065811100d1044e00480c31bf207cc3a482d1048a0c940d1812f048d01a60b9817906e60e340e7920d113607dcb0a8069037a0b448a491251d2e1c0c37c86ff041e570c00091450bc2227c9a5410f8f524834b0a8d56821b00241b9856304ca044c0b8848512190426004848b006e0a4cae095170376060425640f5944202843b740c18ca20302074c1e302b903969d1931705b50386312927126560b6a06ac0090ac61b6205fcb490011016600489330012016407a80bf01aa562c1448d16817f02fc02cc00d00b256cc6864059801234642c080470306341c26d84990a1212d41cc8f33268a066c0d580f7021216fc0708059040a345c278883f0ee6240423b827a81c3002426d848b0452028a05fc0091a1a011c07a800d064a1a3c0c18205096a4a0c8f14059817e00340048b731a1a341c18f84991a3215f4023800502fa12d41cc868f03064a0c7999345040a066c0d580f709e246bc84885bf107e4974087822700b21dcc7fe91c5207645e46c7827a817f00246868d07063e1264aac8c6101b206c405f801c81ab00240238c991a320e4c38b858b03aa158c994958b094204340898477005a2dcc0c180d92732110c1bf90bd01aa03dc0d68c608147015cad8409bab060022043c00900a6089c0b2828326524c9c2b392ba810700248a59119228216c4551835e80d7002429e85350b5a151c1b48543005a122c041806b1c9e021c18081a91d09021e004835d0a8e0da42a1853d0a6a16b4016848b0e2a0d9c3898711060a0b5c4c482dc810701ac01580090a6a01ac0f681ef00a603840a3854706d2150c29e85ad005a122c006869306ce1c3c15882a927321ab498780090a7a14d42d687110d1e150c4d781430502394a035c0090a8e0da42a1853d0a6a16b4006802d09161a4c1b3870f013601ac0418e2d02de064c9cc82af03ea36f2041ce99038235f2035c0090a8e0da42a1853d0a6a16b4006802d091610ac218806b2412021a035c009001a14f429a869306ce0da41ae870f0a8605bc0c993e3009a4e64014816502ea0abc10981dd010601ac05d8dde813700242a383690a8614f429a85ad005a122c04d86ff1c5a134c188409b8d260d9c1b4853d0a6a1c3c2a1816f03264e641578f131d41021e0f08e2c8107068c729402b8012159c1c081ed010e020c015832d00120854aac931503ba4c5c79f40338cbe00ca043c2410055020e00483810ace07b4004802b0136005c043808308ae13ea04dc0090136129c0b286eb2a4e002203dc07b2839017e00483812ac500ae004802b03ae569c1a6402b80120e042b3802b03d901265548a9312722a9a01bc43d038500ae00480e9005500ce90280088057002449983972ab20e04131856703a60acc006802b014600dc1b58761064612ac190859703ba045438186ff03de09c402f812d00660c94152950b027e0c94000843d01c613941f3864b2132427c10580490bea0d6440486910b6e08fc34a90ba8067017c37f870304de0acc0198001222a038c072412d84c60a5c16c823081cb1c0c0ef90df009217d407287c10f921a440c3823f06b23f8c1a4919a8067017c15980b3006601ec14b8f3b051e11741bb846d0be604b208ac0092ab2074c1c080a3006e098c191839706d60c842cb81dd0ec200ac0068933056609c4a9a85b100be1c04a3f848f022a04fe03d8f3e825b0124309823f246a0d6208ac00101c6045411f869110de04b47ed8dcd23f21f348c1412d89ca0f948574115827e04b408a413f9fb637348cf412d837e426a071c60f0735028e004802b072e55642b385430a7a028c16484ce81471c541b186ad0d664c3c05183370b8a1bec37580e307ea070a071d269087900ae00483970702159c0158037261e0d8c29e83c1066d00ae00494e3072e098c071853d00561be4a95402b8012074c1c086290e2a04b429e8363098e140caac826f0ace0cdc47487050e9202349cc83d1055e00ac07087830c1606dc1f681dd09ae266c74082a30be6277c7cc412d8db6)))) (q (q (ReplayFast.packedGroup 6 0x3404a80448197082468340c986fe345a058c6f91e7d014621380510161031e84e81bf2209031637f81d6818701b404889ae8183452489884e3215d011e02380c8816f3d4c8a4406b86ae01aa00cc11b003200ba056c2871aa10286003825c813f00140bd929b1c6a0a9c0ac4099825e0404022408d897e3fa412b91b480f31794077817280eb0784006403d823a412401e910a80d3061c9c0800a80af015c1684059873202dc1014057801a068c1b7404d860a093c158404184a600ee01d8d9b0f86027a01fc70300470a54010c007091d0026004802127ea004c00380c3001200849fa91250026001c89f831322650086004802110f2001c0b840098042001c0688023001200b60f7802e8047051ca6d4021800e07bc0038041052a00243a480f8802f001c14a4013800e07ba004c007000a01fc03683da800f008400383df0012014443c83d9025648fa004c009000e005c00983df046a031c0028021001a4a5415580ad013208ca010c0210182002600383df0011008600b80068027001c1ef8005002603d49ad9277073e06f401093810cee57e4125819906a60304a7a964a80430f7c00380f526b649dc1cf8005014208ec4238601018249c40734017818e0f7c0ce400781b200842228059179e013401f805700f200341ef9295000e1d240638477000a048c0568d170aba008c062812b1a1a3464192820509d6005c8d6402387be001409d88792b8205fc11a4021809a00fc02b8079001a0f7c94a80070e92031c00280ad0042031409a813b10f2570411a8e6f075e1d346424021815a4a54010813b2b820eea010c12b05a20c941d04017a2ee477c4689038800f013403c803f00ae00341ef9295018e001400380510132008400b8bf91cde37f4084401780a2005c00d800d07be4a540f3865b021100860638079000e016c0b9800507be0134006929500a2026406c805900ea2d541c583090039001e0638005009a01e401f8057002e001c1ef929507b20f5c9e385c7028e0aac7378021176204bc09987190b7e12940164021800a0f7c03c9295018e4f1c1558e6f18c20f5c026803f00ae005c0068021030213bc1a7836d05ca03ac625402198c203641ef806916bd005e00683df252a031c002801707ae4f1c15580210942131c0b980231cde318463d8bb102723982011c017004600140e485bf032d00861ef801707ae051c01083d90c0a031c00284d3278e4a5404680cb021e055c74d8e95062a3a2a065d1492262454c887902d21d21f2c8ad4079807e015c02680c080af031c1ef80dc807f015c31883df24e21714026807901820f5411b83d9035a014401f40c187be0e7203cc3df00ae49c402686310b8a01e41ea839c80f30f7c93881ad00f200dc11b832b021501e60a3812f07be052410080c103b6006c1ec82b880af001403c8057029225fa02bc04d0b8a0f7c02b8635006e08dc197810a80af031c00285c507be044402683df00ae0f5411b81e480f303d402680c707be001403c814901f64a541558f5b1cde2fe203cc00505b600342e280c707be01e431780e1020604442e2862f036e032c65d4103800a0b6c07a85c5009a036406383df02460f5465681b120c647348e7919323a240dc8d482790fc9032e64c838f00da003406c83df02ee07440658cb881c3326400680d907be0a741928cad195e06dc0bb81d100da32ec65c838f019700743a6830916c61bfc0dc4079800a0b6c02683df00f20c943c58cae80f3013431a800505b603d406c80c707be048c3738caf040a477c10891e120ca478c8ca91ad252a13443f2404d809a03d431386230c4a036406383df000a01e40a48af705b600344bf80cb04220814381818d195d032e14e8325195a06b46574079809a18942e283df0e0601cc1ea823707c1013600280c707be19242fd804d02aa5254039404d87be19242fc8005018e1e142fe85fb009a5914a27814907be032c0638005020601e4b2b83ba80f3077c92e897f03c5013600283df01c219242fd8129000a0b6c1ef86490bf2031c3c285fd0bf6032c0aa8079018e0f7c00280b1009a39bc26a83c518f104a61ef814900e5031e063814f07be04a4086814700e6015c94794a9051504a609481610e0605e20b0c129018e053c1ef963300e504ce1cc817c8253031c0a780fb87be015a016c02d0225031e1ef8005018e053c023814f07be52d400280c701933f3489f831b224d031e9ba85c714d2171444e929529b64a04241806d018a128401681d306aa0d94154961c8183300402680b7873206ac0994061895a4b1201fc4ad0215004e01f8061025a1dbc1f980610c86004a01fc03f091d018601f8703091e00bc08d80c72b81015e07d805705de0d2488a4057a27e02dc88b404782520bbc18e9124807f04b408a865b299a03240608057007e1c0c01b8293252a12b4023832b1eb601848a6914305de3f4201fc65b000a00fc02b812d01920584ae0807280af05a402b40c180ae03040b4c21f025a0324381839c818304b402b80c9021e196c002803f0b920304016816902ea12a40858195098e17dc01b4195821608dc0394175825a032432d8005007e058427f95c10dee00da064c65b000a00fc33b81750ede0fcc1f7928102c202141454057825a00143b7820d00ae0324020405780ae4f1a064c12d0575029637b80be8033) (q (ReplayFast.packedGroup 6 0xdc197832b0e021ba4000802f016e061c03481e905b606a401e403580da04bc0124027821e009cb0b832f0e09004e009812f00da12b4297920100624c3c2f24031800601b409781448053000c036812f095a018403995e3008d004e001806d025e00a4030800d03ba0c9400940298052000c0cd85390a5e07cc01884d30a5e07b40f582a1065e0cac017403180da04bc2569611000607cc0cd832f0dd200be001806d03ba04fc00083f9006213848799133005e437a018c00300da077409f912321b643bc017c10f0492373405b4029800601b4097852f095a30040e2802900f100b600181d507062cbc0668044804f10bc047402580064f240e24019800607cc01681270032009c15e802503b9009e001929f005a002421b84b7004e01ec10c804f247639ac04c904e804b0edc37c83c28033000c0f9800d005a049c08d802f04d2086404480db0006046c00681f304d2077402d8049004a006448881e900560ac2012c003031e05bc96e95a280330bc40158014802f058c5cb401582da001a009c0970089002600180b3007e000c2478018800f000c022400581ee0692001c0070012000c0099135229a001422f91268007000c07780388013001c03380030c6e001400a803900110056003802e8013005c00280310566000c0048123015200540a08025006a407c468955721b500d6002845f00dd00960048015015200c40a080170566000c091902911a2555c8724015800a01bc09b805c800b00540128007000a01ec07440258062005400280e501ea000a00bc031002a00940048007000a048c8818fc3014e005c1179317085a507487f910705b6085c0a0901a802f001400b80350e06441a01ac005001200947e180a9000e000c31b84370c02045c01a80398c9e03d43444035800a442c037800508be4402018c03100b2001c14a874900ce2e9c62083f7181100c6018802500060024003800502ba057c7e184350d9e3dd47e04031801202a40038091052a005400180050dfe1c0c07a96451c5e4b2c300808901d50056003806d039e05c40018059000a00c401a815d002a064408540358012001c0488295006a10b405240358062000c07a9645000e05c404e8059013e092c14a874900da073c00280d9006a4b2c367815b0096064406580b5078900d66048c21174e197461f40318012000c0188015014e001c04e824b0cee02a40d780ae8063001c016c0c3052900960098031005a0014003808b02be057405e800300b20024017811b15f6020430081c3004a048493583970d1500c6045800300260014003815f001200bc08d8afb262e18040e1402d8116000c00ac005000e057c14a801502e238d41154015800e024414a800502ba057c03e8227001256c40628e34800700540168fcb0006018c03290a5065643ca001c02d000600c400a8fcb228200d488a800902460104a7190de805b0014003801502be003401c81bb00a6057405e8059005a0204090802502ce00ec0368171039e064a01dc081274649ac355402d802a00b201cc015007200ec0164039802a0034002800702be057411382590072070401880df01b100ee00a8007001a0cac002815f02ba089c12c803903823f0402c832f0002187405e80b90566002421284651f9a178c31d886f0d2208e201cc005000e00540ae815f0656089c01880030012048c7da906f006a093403290730076538c8364031800a001c00a815f02ba44cc7e4800d037e0704851822720ed00560098039001200c400a842705c2000c01880390012005421381fb000e019c2f18043209a4144308845f06b6415c43788750d1e48fc34892cd250a0acc3c780712a8a12ac8219047067a0cd40ec4043800600c401c8009002a109c0fd80070086027400682950e920164091805129c64f2a028c255174e014408280dc80a32e9c61089391871010e0048015084e00e40188147021a064c03a904108c241d200ac009000e10dc00a80430139005606c800d0142001c033803100b2001498b807b05b625fc4d88c9919720a0428580151975010e00380d9021a051c0218083032641f2021c147021a028a01cc009000a001c018815b014e000c03791372266413c028842d222644d46ec90f1262e027407986eb010e000455180be80630364003806700120504054800501ae109c037803108be00e491f94e302d60aac73781b4807345542299028806344a4229901e8007001c00480050246440c8848003220e00c4219842d21fe113c2f680392092050480d804306a20cfc4064039800a44040038461220500c60029105000e05740af8fc3001a031c0e0822720e1000e00291050012001c31b803102ba057c7e180bd15f6003406381c1000641c2018c0052212001c8818009014e00e48808051006243fa01cc0052212001c88184612092050401c901a81bf3f3c2278fc4817f41cc01890768147001c0c9807501bd01660048007096a0164ad980a9014500b6003802c80df0384009800701ce03e486e8091017e001c002800122660eb403740f98012001c009802f090210dc04480b50c1205ac003809109a61e3a077c115002d03ae0eb83dc81cf1be400b40e1800e448a06ec5ef04ee0bdcaeb822081930dcc064404b800e001488190ff08a2406a011c02308560a5200dc01b0096077a02cc12f00b1023604690dc81a3) (ReplayFast.packedGroup 5 0xec42f88005193100e60138d16806b001c1c78eb901b100c60138b970006001c0048b73005e391c1ba8b63034a03dc016925910021e4409e80d116a900be00181f2805b007c0034009804e0034004814b1aba34645cc8beb0ac20e3478b801c8013001c0048b73168a502490687fb07722d52004c00d004e00245e783eb17d10026003802701920e5400440298002001c0148389071611c490981f1197900a60038eb91731009e000824b025a044a012c6550d11008e0018144803704349004019821a034a009c18b0035002e0358e9080133c6406c4001800601b4097852f0016086400980250012008c0008407010a0cc40e39315064e0ae402694e3084607cc04682db056a3022000c00b002600940118009001a14bc29c80190846133c08782670006002c0048013004a008c00c84230956003403681dd025e04fc36086f50002038c0228057073642947dc909f012a503c9ae4019825e0062011c06d0a5e14e411784cf0dfe008a012c013001601b429785392c66109438084ce8027002c006806d002600940c98029004e06ea014c003025e0094009800b0432003403681dd095a101c04281c72a1a49a42e885c50c8a1b1c0968295085603b4193947f009a3d6ca8d80fc804b003429780250bca07ac0148031037500a6009800b00da009e9fa842b00a90096001801300160864006806d025e04fc35994d3262a49a4a0e9283023217442e286c7025a5614ade9249052a054421582db02860a0400a909c8027002c036812f004a004c359931524d249ac94186450e0a043c00c401380160034036812f0a5e17940f5803100250096001800b0432003403681dd025e064c01384ad080e021408f81c72a1a49a401285c50c8a08c438283271eb61d24087804d270e0122013c06d025e004e0dd93f5289e10ac00c400b8006003403681dd025e004c0138029021e00bc01a819f0016061c0c981bb043e0f145f0802d01e2068c80a4035800601b40ee80130dea3cfa017c003002601b40ee8029021e0304013800d025e04fc05680571c6100a6001801300da00a40ee40278006004c03681dd004e00a600181f3147d009e001806d03ba004c79f810f01820034097813f0a5e14e400486f5099e10c4013819b008a015c7dc80951b99009e00180090a7214bc03681dd00263cfc37a84cf08620f4c0eb810f018204bc0b7818f25ba009c0d39433008a36dca8d4027800601b4097813f002e011406c80570309004e036812f0a5e14e42568013004e00a423b832f0656392401280d50d8200ba013c02700530a5401a83fc804f000c036812f095a00a420381dd027e11dc0878027006a))) (q (ReplayFast.packedGroup 4 0x34010836f00321edc3d5881f002a004400b802b18c1008668b80d90aba111409a8d190b021c1c3a48107002e07341bc87a91092125cae44007927e001a00fce01000d000e00181dc8037000c17c4019a812001a00acf87000d004e713800680233864003400f85ea001a004c0cf000d00060008112800b0024002400b81fe001a004c00100060024086811300164dec05881dc80170004003810d013601fc0078021001a0024005802b0d1e10ac0a18183002a0ac46b680930261002e01380110856002a008c003004e19dc9bd81dd1e7e1b2400881fd034602ea008d1292282138c85440098006002403b80130155002600680270012002e00180070cee0bc4182814c8013002408681d30702017c0b280330002044c017800b0e0600dc000832706421acc263801080130214004805f02ca00ca004c001010a043403f80210846003c089802f00161bfc0048019262a008c0b940198002000c0e9810d034213d43d1801a80130004001810d00fe0084214809b03a600bc00584ad2a0a0cac1f484f50a960064182802502a50016002800902963462004c0050012052c5cc4009800e0014004801f005e00a41588031000d00a6003802f004e443c08a803100520362018c1a501ee24fc06c4005801200b40048031006a00bc01c80d9000e) (q (ReplayFast.packedGroup 2 0xc09a8011000a1d2401780d90016003c0838017005a001a005c0f70016487c1b7400f8022000c09a800506de0e34009920d0ff600540078dcc802b0dbc1c68125003900460018135000a1d2468b8d190b0200bc06c80111932060c00f8189104e0dbc3d58107002a005a008c00501b2000c09a8d191a2e) (ReplayFast.packedGroup 1 0x143a48001000e0034125814b000a051c056810d002e000c284856e800f001412580d90296043400b8009028e02b4001800d003614248114003804e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39141 : (runProg 6 (evenMask 217) (s39141,get4 s39141 0) p39141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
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
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h80 h91 h92 h102 h103 h108 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u92 (R u91 Z1443 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1446 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1448 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1449 91) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,Z6857,(R u1 Z3 1)⟩,⟨(R Z772 u80 80),Z4587,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1822,(R (R Z5331 u84 84) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z6124,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z127 65),Z3817,(R (R Z7199 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1117,(R Z4752 u84 84),Z1117,Z1117⟩,⟨Z2041,Z5501,Z2041,Z2041⟩,⟨(R u39 Z2807 39),(R (R Z6300 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4102 u76 76),(R (R Z7425 u16 16) u80 80),(R u39 Z310 39)⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R Z4970 u76 76) u102 102),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R Z2240 u108 108),(R (R Z5724 u96 96) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6444,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z475,Z4315,(R Z7550 u108 108),Z475⟩,⟨(R u93 Z1534 93),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5976,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3357,(R Z6640 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3675,(R (R Z6938 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z905,Z4652,Z905,Z905⟩,⟨Z1838,(R (R (R (R Z5369 u56 56) u84 84) u96 96) u120 120),Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6162,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z165,Z3861,(R (R Z7298 u16 16) u80 80),Z165⟩,⟨Z1138,Z4783,Z1138,Z1138⟩,⟨(R u109 Z2110 109),(R Z5552 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4154 u102 102),(R (R Z7452 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u92 (R u91 Z1389 91) 92),(R (R Z5027 u76 76) u102 102),(R u92 (R u91 Z1389 91) 92),(R u92 (R u91 Z1389 91) 92)⟩,⟨(R u45 Z2297 45),(R (R Z5770 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3183,Z6486,Z3183,Z3183⟩⟩,⟨⟨Z517,Z4396,Z7618,Z517⟩,⟨(R u93 Z1595 93),(R (R Z5197 u84 84) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2460 u16 16),Z6014,(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3433,Z6674,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R (R Z7038 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u91 Z979 91),Z4686,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1870 u108 108),(R (R (R Z5414 u56 56) u84 84) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6206 u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3887,Z7362,(R u65 Z233 65)⟩,⟨Z1178,(R Z4828 u90 90),Z1178,Z1178⟩,⟨Z2160,(R (R Z5601 u90 90) u96 96),Z2160,Z2160⟩,⟨(R u124 Z2984 124),Z6366,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z380,(R Z4203 u90 90),(R (R (R Z7469 u16 16) u80 80) u108 108),Z380⟩,⟨(R u29 Z1472 29),(R Z5064 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),(R Z5805 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3259,Z6558,Z3259,Z3259⟩⟩,⟨⟨Z580,(R Z4445 u90 90),Z7687,Z580⟩,⟨Z1723,(R (R Z5236 u90 90) u96 96),Z1723,Z1723⟩,⟨(R u49 Z2502 49),Z6048,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3488,(R (R Z6780 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,Z7110,(R u1 Z89 1)⟩,⟨(R u29 Z1051 29),(R (R Z4719 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u39 Z1984 39),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2751,Z6256,Z2751,Z2751⟩⟩,⟨⟨Z281,(R Z4054 u76 76),(R (R Z7405 u16 16) u80 80),Z281⟩,⟨Z1200,(R (R Z4900 u56 56) u120 120),Z1200,Z1200⟩,⟨Z2197,(R (R (R Z5634 u56 56) u90 90) u120 120),Z2197,Z2197⟩,⟨(R u124 Z3030 124),Z6410,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4251,(R (R Z7485 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),Z5101,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z5883,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3318,Z6594,Z3318,Z3318⟩⟩,⟨⟨(R Z694 u16 16),(R Z4531 u96 96),(R Z7777 u108 108),(R Z694 u16 16)⟩,⟨(R u39 Z1770 39),(R (R Z5294 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2521 113),Z6086,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3540,Z6810,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z6865 u108 108),(R u1 Z9 1)⟩,⟨Z830,(R Z4600 u102 102),Z830,Z830⟩,⟨Z1826,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2558 113),Z6136,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z139,Z3841,(R Z7250 u108 108),Z139⟩,⟨Z1121,(R Z4759 u102 102),Z1121,Z1121⟩,⟨(R Z2056 u56 56),(R (R Z5512 u90 90) u102 102),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6312 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z328,(R (R (R Z4108 u56 56) u76 76) u120 120),(R (R Z7429 u16 16) u80 80),Z328⟩,⟨(R u29 Z1260 29),(R (R (R Z4980 u76 76) u90 90) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2246,(R Z5737 u96 96),Z2246,Z2246⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6460,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z483,(R Z4334 u102 102),Z7560,Z483⟩,⟨Z1553,Z5173,Z1553,Z1553⟩,⟨(R u109 Z2411 109),Z5984,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3375,(R Z6648 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R (R Z6942 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z928,(R (R Z4660 u56 56) u120 120),Z928,Z928⟩,⟨Z1850,(R Z5375 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2612 113),Z6172,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z180,Z3874,(R (R Z7302 u16 16) u80 80),Z180⟩,⟨Z1143,(R (R Z4788 u84 84) u96 96),Z1143,Z1143⟩,⟨Z2133,(R Z5558 u102 102),Z2133,Z2133⟩,⟨Z2953,(R (R Z6336 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z357,Z4168,(R (R Z7456 u16 16) u80 80),Z357⟩,⟨(R u92 (R u91 Z1393 91) 92),(R Z5042 u76 76),(R u92 (R u91 Z1393 91) 92),(R u92 (R u91 Z1393 91) 92)⟩,⟨(R u45 Z2303 45),Z5777,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3207,Z6536,Z3207,Z3207⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4407 u56 56) u120 120),(R Z7645 u108 108),(R Z536 u27 27)⟩,⟨(R Z1630 u16 16),(R Z5206 u84 84),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2482 u108 108),Z6022,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3451,Z6694,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R (R Z7070 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z992,Z4692,Z992,Z992⟩,⟨(R (R Z1920 u102 102) u103 103),Z5426,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6218,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z255,(R Z3974 u76 76),Z7375,Z255⟩,⟨Z1182,(R Z4837 u90 90),Z1182,Z1182⟩,⟨Z2179,(R (R Z5606 u90 90) u96 96),Z2179,Z2179⟩,⟨Z2999,Z6378,Z2999,Z2999⟩⟩,⟨⟨Z386,Z4226,(R (R (R Z7473 u16 16) u80 80) u108 108),Z386⟩,⟨(R u29 Z1476 29),(R (R Z5075 u84 84) u90 90),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z5838,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3264,Z6568,Z3264,Z3264⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z4453 u56 56) u90 90) u120 120),(R Z7741 u108 108),(R (R Z591 u16 16) u28 28)⟩,⟨Z1734,(R Z5246 u90 90),Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z6056,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R (R Z6785 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3771,(R (R Z7173 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4732,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1996 39),Z5467,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2755 u56 56),(R Z6268 u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z290,(R (R Z4070 u76 76) u90 90),(R (R Z7410 u16 16) u80 80),Z290⟩,⟨Z1206,(R (R Z4924 u76 76) u90 90),Z1206,Z1206⟩,⟨Z2204,(R Z5642 u90 90),Z2204,Z2204⟩,⟨(R u124 (R u91 Z3034 91) 124),Z6418,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4258 u84 84),(R Z7494 u108 108),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),(R Z5121 u90 90),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z5923,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,(R Z6602 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4539 u56 56) u96 96) u120 120),Z7785,(R Z718 u80 80)⟩,⟨Z1799,(R (R Z5308 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z6094,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3547,Z6821,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3639,(R (R Z6886 u16 16) u80 80),(R u1 Z13 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4607 u56 56) u102 102) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,(R (R Z5345 u84 84) u90 90),Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z6146,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z148,Z3848,Z7261,Z148⟩,⟨Z1128,Z4767,Z1128,Z1128⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z5519 u90 90),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6320 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z334,(R Z4126 u84 84),(R (R Z7444 u16 16) u80 80),Z334⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5005 u76 76) u96 96),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2255,(R Z5742 u96 96),Z2255,Z2255⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6470,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z507 u76 76),Z4350,Z7577,(R Z507 u76 76)⟩,⟨(R u29 Z1567 29),Z5181,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z5996,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3395,Z6654,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R Z6952 u108 108),(R u65 Z32 65)⟩,⟨(R (R Z933 u84 84) u90 90),Z4670,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1857,(R (R Z5383 u84 84) u102 102),Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6182,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3878,Z7308,(R (R Z191 u76 76) u84 84)⟩,⟨Z1147,(R Z4793 u84 84),Z1147,Z1147⟩,⟨Z2146,Z5575,Z2146,Z2146⟩,⟨(R Z2967 u60 60),(R (R Z6342 u16 16) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z365,(R (R Z4176 u56 56) u120 120),(R (R Z7460 u16 16) u80 80),Z365⟩,⟨(R u91 Z1400 91),(R (R (R Z5047 u56 56) u76 76) u120 120),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u109 Z2314 109),(R (R Z5785 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3216,(R Z6542 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u91 Z555 91),Z4418,Z7659,(R u91 Z555 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5218 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6030,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3456,Z6717,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u65 Z65 65)⟩,⟨Z999,Z4702,Z999,Z999⟩,⟨Z1937,(R (R Z5434 u90 90) u102 102),Z1937,Z1937⟩,⟨(R u113 Z2713 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z263,(R Z4008 u96 96),Z7391,Z263⟩,⟨Z1187,(R (R Z4864 u56 56) u120 120),Z1187,Z1187⟩,⟨(R Z2184 u108 108),(R Z5612 u90 90),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3021 u27 27) u60 60),Z6388,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨Z395,Z4234,(R (R Z7477 u16 16) u80 80),Z395⟩,⟨(R u93 Z1485 93),(R Z5081 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R (R Z5849 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3280,Z6578,Z3280,Z3280⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4462 u90 90),(R Z7750 u108 108),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1752,(R Z5266 u96 96),Z1752,Z1752⟩,⟨(R u113 Z2512 113),Z6068,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,(R (R Z6789 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R (R Z7190 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1101,(R (R Z4738 u76 76) u90 90),Z1101,Z1101⟩,⟨(R u39 Z2001 39),(R Z5476 u102 102),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6278,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4082 u76 76),(R (R Z7415 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1213,(R (R (R Z4939 u76 76) u84 84) u90 90),Z1213,Z1213⟩,⟨Z2211,(R (R (R Z5648 u56 56) u90 90) u120 120),Z2211,Z2211⟩,⟨(R u91 Z3044 91),Z6428,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z459,(R (R Z4278 u84 84) u102 102),Z7506,Z459⟩,⟨(R u29 Z1502 29),(R Z5141 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z5958,Z2382,Z2382⟩,⟨Z3333,Z6612,Z3333,Z3333⟩⟩,⟨⟨Z722,(R Z4551 u96 96),(R Z7801 u108 108),Z722⟩,⟨(R Z1813 u103 103),(R Z5317 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z6108,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3566,(R Z6841 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R (R Z6933 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4618 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,(R (R (R Z5364 u84 84) u96 96) u102 102),Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6154,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z161,Z3854,(R (R Z7293 u16 16) u80 80),Z161⟩,⟨Z1134,(R Z4775 u102 102),Z1134,Z1134⟩,⟨(R u45 Z2084 45),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2907 49),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4138 u90 90),(R (R Z7448 u16 16) u80 80),(R Z348 u103 103)⟩,⟨(R Z1329 u28 28),(R (R (R Z5017 u56 56) u76 76) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2264,(R (R (R Z5749 u56 56) u96 96) u120 120),Z2264,Z2264⟩,⟨Z3169,Z6478,Z3169,Z3169⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4356 u56 56) u120 120),Z7608,(R (R Z511 u76 76) u90 90)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5189 u56 56) u120 120),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2456,Z6006,Z2456,Z2456⟩,⟨Z3417,Z6664,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R Z7002 u108 108),(R u1 Z37 1)⟩,⟨(R Z958 u27 27),(R (R Z4677 u56 56) u120 120),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R Z1866 u108 108),(R (R (R Z5404 u56 56) u84 84) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6198,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R Z7325 u108 108),(R u1 Z201 1)⟩,⟨Z1158,(R (R Z4809 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2156,(R (R Z5582 u56 56) u120 120),Z2156,Z2156⟩,⟨(R u124 Z2973 124),Z6350,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4190 u84 84),(R (R Z7464 u16 16) u80 80),(R Z375 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5057 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R Z5800 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,Z6550,Z3242,Z3242⟩⟩,⟨⟨(R Z560 u76 76),(R Z4431 u90 90),(R Z7669 u108 108),(R Z560 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5229,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),Z6038,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3463,(R (R Z6764 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R (R Z7080 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1008,(R (R Z4715 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1946,(R Z5441 u90 90),Z1946,Z1946⟩,⟨Z2731,Z6244,Z2731,Z2731⟩⟩,⟨⟨Z269,(R (R Z4034 u56 56) u120 120),(R (R Z7401 u16 16) u80 80),Z269⟩,⟨Z1196,(R (R Z4885 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z2188 u108 108),(R (R Z5620 u90 90) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3025 u27 27),Z6396,(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨Z402,Z4246,(R (R Z7481 u16 16) u80 80),Z402⟩,⟨(R u93 Z1490 93),(R Z5089 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3296 124),Z6586,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4519 u96 96) u102 102),Z7770,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1761 u102 102),(R Z5279 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2516 113),Z6078,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,Z6794,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u65 Z117 65)⟩,⟨Z1111,(R (R (R Z4747 u56 56) u76 76) u120 120),Z1111,Z1111⟩,⟨(R u39 Z2031 39),(R (R Z5490 u56 56) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2785 u102 102),Z6288,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u39 Z304 39),(R Z4095 u76 76),(R (R Z7419 u16 16) u80 80),(R u39 Z304 39)⟩,⟨(R Z1225 u56 56),(R Z4959 u76 76),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z2236 u108 108),(R (R Z5719 u96 96) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z6436,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z470,(R (R (R Z4298 u56 56) u84 84) u120 120),Z7535,Z470⟩,⟨(R u29 Z1507 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z5966,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,(R Z6630 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z748 u16 16),(R Z4556 u102 102),(R Z7822 u108 108),(R Z748 u16 16)⟩,⟨Z1818,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6116,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3613,Z6850,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,Z6858,(R u1 Z6 1)⟩,⟨(R Z773 u80 80),(R Z4594 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1823,(R Z5333 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2555 113),Z6130,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3821,(R (R Z7200 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1118,Z4753,Z1118,Z1118⟩,⟨Z2043,Z5502,Z2043,Z2043⟩,⟨(R Z2809 u56 56),(R (R Z6302 u16 16) u80 80),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u39 Z315 39),(R (R (R Z4105 u56 56) u76 76) u120 120),(R (R Z7426 u16 16) u80 80),(R u39 Z315 39)⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R Z4972 u76 76),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z2241,(R Z5732 u96 96),Z2241,Z2241⟩,⟨(R u124 (R u92 Z3096 92) 124),Z6454,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z476,Z4316,(R Z7551 u108 108),Z476⟩,⟨(R u93 Z1535 93),(R Z5163 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5978,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3359,(R Z6642 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,(R (R (R Z6939 u16 16) u80 80) u108 108),(R u65 Z25 65)⟩,⟨Z906,Z4654,Z906,Z906⟩,⟨Z1845,(R (R Z5371 u84 84) u96 96),Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z6164,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z166,Z3866,(R (R Z7299 u16 16) u80 80),Z166⟩,⟨Z1139,(R Z4784 u84 84),Z1139,Z1139⟩,⟨(R u109 Z2115 109),(R Z5553 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,(R (R Z6333 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z353,(R Z4156 u102 102),(R (R Z7453 u16 16) u80 80),Z353⟩,⟨(R u92 (R u91 Z1390 91) 92),(R Z5036 u76 76),(R u92 (R u91 Z1390 91) 92),(R u92 (R u91 Z1390 91) 92)⟩,⟨(R u45 Z2298 45),Z5772,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,Z6488,Z3195,Z3195⟩⟩,⟨⟨Z519,Z4398,Z7622,Z519⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5198 u84 84),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R Z2461 u16 16),Z6016,(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3434,Z6676,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R (R Z7053 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u91 Z980 91),Z4688,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1871,(R Z5417 u84 84),Z1871,Z1871⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6208 u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3923 u90 90),Z7364,(R u65 Z239 65)⟩,⟨Z1179,(R (R Z4829 u90 90) u102 102),Z1179,Z1179⟩,⟨Z2162,(R (R Z5602 u90 90) u96 96),Z2162,Z2162⟩,⟨(R u124 Z2986 124),Z6368,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z382,(R Z4211 u96 96),(R (R (R Z7470 u16 16) u80 80) u108 108),Z382⟩,⟨(R u29 Z1473 29),Z5067,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,Z6560,Z3260,Z3260⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4446 u90 90),(R Z7734 u108 108),(R (R Z586 u16 16) u28 28)⟩,⟨Z1729,(R (R Z5238 u90 90) u102 102),Z1729,Z1729⟩,⟨(R u49 Z2505 49),Z6050,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R (R Z6781 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R Z7130 u108 108),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R (R Z4720 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1987 39),(R Z5462 u96 96),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2752,Z6258,Z2752,Z2752⟩⟩,⟨⟨Z284,(R Z4055 u76 76),(R (R Z7406 u16 16) u80 80),Z284⟩,⟨Z1201,(R (R Z4910 u76 76) u96 96),Z1201,Z1201⟩,⟨Z2198,(R Z5638 u90 90),Z2198,Z2198⟩,⟨(R u124 Z3031 124),Z6412,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4252,(R (R Z7486 u16 16) u80 80),(R u1 Z414 1)⟩,⟨(R u93 Z1495 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z5899,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,Z6596,Z3319,Z3319⟩⟩,⟨⟨(R Z695 u16 16),(R Z4534 u96 96),(R Z7778 u108 108),(R Z695 u16 16)⟩,⟨(R u39 Z1782 39),(R (R Z5299 u56 56) u120 120),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2523 49),Z6088,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3542,(R Z6811 u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,Z6869,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4603 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,(R (R (R Z5341 u84 84) u90 90) u96 96),Z1827,Z1827⟩,⟨Z2575,Z6138,Z2575,Z2575⟩⟩,⟨⟨Z141,Z3843,Z7251,Z141⟩,⟨Z1122,Z4761,Z1122,Z1122⟩,⟨Z2074,(R Z5515 u90 90),Z2074,Z2074⟩,⟨(R Z2835 u120 120),(R (R Z6314 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z329,(R Z4114 u76 76),(R (R Z7430 u16 16) u80 80),Z329⟩,⟨(R u29 Z1261 29),(R (R (R (R Z4987 u56 56) u76 76) u90 90) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2249,(R Z5738 u96 96),Z2249,Z2249⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6462,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z492,(R Z4336 u102 102),Z7565,Z492⟩,⟨(R u29 Z1555 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z5990,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3378,(R Z6650 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3688,(R (R Z6944 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z930 u84 84) u90 90),Z4666,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1851,(R Z5376 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3875,(R (R Z7303 u16 16) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z1144,(R Z4789 u84 84),Z1144,Z1144⟩,⟨Z2136,Z5566,Z2136,Z2136⟩,⟨Z2956,(R (R Z6338 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z359,Z4171,(R (R Z7457 u16 16) u80 80),Z359⟩,⟨(R u92 (R u91 Z1394 91) 92),(R (R (R Z5043 u56 56) u76 76) u120 120),(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,⟨(R u45 Z2306 45),(R (R Z5779 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3208,Z6538,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4408 u56 56) u120 120),Z7651,(R u91 Z550 91)⟩,⟨(R (R Z1631 u16 16) u28 28),(R Z5209 u90 90),(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6024,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3452,Z6696,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R (R Z7072 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z993,(R (R Z4694 u56 56) u120 120),Z993,Z993⟩,⟨Z1931,(R (R Z5427 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2681,Z6220,Z2681,Z2681⟩⟩,⟨⟨Z256,Z3991,Z7376,Z256⟩,⟨Z1183,(R (R Z4850 u96 96) u102 102),Z1183,Z1183⟩,⟨Z2180,(R (R Z5607 u90 90) u96 96),Z2180,Z2180⟩,⟨Z3011,Z6382,Z3011,Z3011⟩⟩,⟨⟨Z389,Z4227,(R (R Z7474 u16 16) u80 80),Z389⟩,⟨(R u29 Z1477 29),(R (R Z5077 u84 84) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3267,Z6570,Z3267,Z3267⟩⟩,⟨⟨Z618,(R (R (R Z4454 u56 56) u90 90) u120 120),Z7742,Z618⟩,⟨Z1735,(R Z5261 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6062,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,Z7180,(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R Z4733 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1998 39),(R (R Z5469 u56 56) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2757 u56 56),Z6270,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z294,(R (R Z4078 u76 76) u96 96),(R (R Z7411 u16 16) u80 80),Z294⟩,⟨Z1207,(R (R Z4926 u76 76) u96 96),Z1207,Z1207⟩,⟨Z2205,(R (R (R Z5643 u56 56) u90 90) u120 120),Z2205,Z2205⟩,⟨(R u124 (R u91 Z3035 91) 124),(R Z6422 u108 108),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4260 u84 84),Z7496,(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),(R (R (R Z5123 u56 56) u90 90) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z5939,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,(R Z6604 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4540 u56 56) u96 96) u120 120),Z7794,(R Z719 u80 80)⟩,⟨Z1800,(R (R Z5309 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z6096,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3550,Z6823,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R (R Z6902 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4608 u56 56) u102 102) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,(R (R Z5346 u84 84) u90 90),Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6148,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z152,Z3850,(R Z7265 u108 108),Z152⟩,⟨Z1131,(R Z4768 u84 84),Z1131,Z1131⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5520 u90 90),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2839 u103 103),(R (R (R Z6321 u16 16) u80 80) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z340,Z4130,(R (R Z7445 u16 16) u80 80),Z340⟩,⟨Z1316,(R (R Z5006 u76 76) u96 96),Z1316,Z1316⟩,⟨Z2257,(R (R (R Z5743 u56 56) u96 96) u120 120),Z2257,Z2257⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6472,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4353 u56 56) u120 120),(R Z7590 u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨(R u29 Z1568 29),Z5182,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2433 u103 103),Z5998,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3397,Z6656,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z6953,(R u65 Z34 65)⟩,⟨(R Z934 u90 90),Z4671,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1860,(R (R Z5384 u84 84) u102 102),Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6186,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3879,Z7311,(R (R Z192 u76 76) u84 84)⟩,⟨Z1148,(R (R (R Z4795 u56 56) u84 84) u120 120),Z1148,Z1148⟩,⟨Z2150,Z5576,Z2150,Z2150⟩,⟨(R Z2968 u60 60),(R (R Z6344 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z366,Z4182,(R (R (R Z7461 u16 16) u80 80) u108 108),Z366⟩,⟨(R u91 Z1403 91),(R (R (R Z5052 u56 56) u76 76) u120 120),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 Z2315 109),(R Z5796 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3234,(R Z6544 u108 108),Z3234,Z3234⟩⟩,⟨⟨Z556,(R (R Z4426 u90 90) u96 96),(R Z7660 u108 108),Z556⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5220,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6032,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3458,(R (R Z6733 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R (R Z7076 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1001,Z4703,Z1001,Z1001⟩,⟨Z1940,(R Z5436 u90 90),Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z265,(R Z4016 u102 102),Z7395,Z265⟩,⟨Z1192,(R Z4869 u102 102),Z1192,Z1192⟩,⟨(R Z2185 u108 108),(R (R (R Z5613 u56 56) u90 90) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3022 u27 27) u60 60),Z6390,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨Z398,(R (R Z4238 u56 56) u120 120),(R (R Z7478 u16 16) u80 80),Z398⟩,⟨(R u93 Z1486 93),(R Z5082 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3285 u56 56) u60 60),Z6580,(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4464 u90 90),(R Z7752 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1753,(R Z5268 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2513 113),Z6070,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,(R (R Z6790 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,(R (R Z7192 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1102,(R Z4741 u76 76),Z1102,Z1102⟩,⟨(R u39 Z2002 39),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2782 u120 120),Z6280,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4086 u76 76) u102 102),(R (R (R Z7416 u16 16) u80 80) u108 108),(R Z298 u102 102)⟩,⟨Z1215,(R (R Z4942 u76 76) u84 84),Z1215,Z1215⟩,⟨Z2214,(R (R (R Z5649 u56 56) u90 90) u120 120),Z2214,Z2214⟩,⟨(R u124 Z3080 124),Z6430,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z460,(R (R Z4280 u84 84) u102 102),Z7510,Z460⟩,⟨(R u29 Z1503 29),(R (R (R Z5144 u56 56) u96 96) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),Z5960,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3335,Z6614,Z3335,Z3335⟩⟩,⟨⟨Z724,(R Z4552 u96 96),(R Z7802 u108 108),Z724⟩,⟨(R Z1814 u103 103),(R (R Z5318 u84 84) u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3570,Z6842,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R (R Z6934 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z883,(R Z4620 u102 102),Z883,Z883⟩,⟨Z1835,(R (R Z5366 u84 84) u96 96),Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6156,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z162,Z3855,(R (R Z7294 u16 16) u80 80),Z162⟩,⟨Z1135,Z4777,Z1135,Z1135⟩,⟨(R u45 Z2089 45),(R Z5541 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2916,(R (R Z6326 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨(R Z349 u103 103),(R Z4147 u96 96),(R (R Z7449 u16 16) u80 80),(R Z349 u103 103)⟩,⟨(R Z1330 u28 28),(R (R Z5022 u76 76) u102 102),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2266 u60 60),(R Z5752 u96 96),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3180,Z6480,Z3180,Z3180⟩⟩,⟨⟨Z512,Z4368,(R Z7612 u108 108),Z512⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z5193 u84 84),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R Z2457 u16 16),Z6008,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3422,Z6666,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,Z7005,(R u1 Z38 1)⟩,⟨Z959,(R (R Z4678 u56 56) u120 120),Z959,Z959⟩,⟨Z1867,(R Z5406 u84 84),Z1867,Z1867⟩,⟨(R (R Z2650 u56 56) u60 60),Z6200,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z218,Z3884,Z7329,Z218⟩,⟨Z1167,Z4812,Z1167,Z1167⟩,⟨Z2157,(R (R Z5583 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u124 Z2975 124),Z6352,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4194,(R (R Z7466 u16 16) u80 80),(R Z377 u16 16)⟩,⟨(R u29 Z1469 29),Z5058,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R Z5801 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3245,Z6552,Z3245,Z3245⟩⟩,⟨⟨Z567,(R (R Z4434 u90 90) u102 102),(R Z7672 u108 108),Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5230,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3464,Z6766,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R (R Z7081 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z1010 u28 28),(R (R Z4716 u56 56) u120 120),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1948,(R Z5442 u90 90),Z1948,Z1948⟩,⟨Z2734,Z6246,Z2734,Z2734⟩⟩,⟨⟨Z270,(R (R Z4035 u56 56) u120 120),(R (R Z7402 u16 16) u80 80),Z270⟩,⟨Z1197,(R (R Z4890 u56 56) u120 120),Z1197,Z1197⟩,⟨Z2189,(R (R (R (R Z5621 u56 56) u90 90) u102 102) u120 120),Z2189,Z2189⟩,⟨(R u124 Z3026 124),Z6398,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4247,(R (R Z7482 u16 16) u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5093 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),(R (R Z5865 u56 56) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3302 124),Z6588,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z671,(R Z4526 u96 96),Z7774,Z671⟩,⟨Z1762,(R (R (R Z5281 u56 56) u102 102) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2517 113),Z6080,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,(R Z6799 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R (R Z7196 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1112,(R Z4749 u76 76),Z1112,Z1112⟩,⟨(R u39 Z2032 39),(R (R Z5495 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z6294 u16 16) u80 80),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u39 Z307 39),(R Z4096 u76 76),(R (R Z7421 u16 16) u80 80),(R u39 Z307 39)⟩,⟨Z1230,(R Z4960 u76 76),Z1230,Z1230⟩,⟨(R Z2237 u108 108),(R (R Z5720 u96 96) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6438,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z471,(R (R (R Z4299 u56 56) u84 84) u120 120),Z7537,Z471⟩,⟨(R u29 Z1508 29),Z5155,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z5970 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3352,(R Z6632 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z750,Z4566,(R Z7823 u108 108),Z750⟩,⟨Z1819,(R (R Z5327 u84 84) u90 90),Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6118,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,Z6851,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R Z6863 u108 108),(R u1 Z7 1)⟩,⟨(R Z774 u80 80),(R Z4595 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1824,(R Z5334 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6132,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3823,Z7237,(R u65 Z129 65)⟩,⟨Z1119,(R Z4755 u90 90),Z1119,Z1119⟩,⟨Z2045,(R (R Z5504 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2828,(R (R Z6304 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u39 Z320 39),(R (R (R Z4106 u56 56) u76 76) u120 120),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u39 Z320 39)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z4975 u56 56) u76 76) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2243,(R Z5733 u96 96),Z2243,Z2243⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6456,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z478,(R Z4326 u96 96),Z7552,Z478⟩,⟨(R u93 Z1536 93),(R Z5164 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),Z5980,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3363,(R Z6644 u108 108),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3680,(R (R Z6940 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z907,(R (R Z4658 u56 56) u120 120),Z907,Z907⟩,⟨Z1847,(R (R Z5372 u84 84) u96 96),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6166,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z167,Z3868,(R (R (R Z7300 u16 16) u80 80) u108 108),Z167⟩,⟨Z1140,(R Z4785 u84 84),Z1140,Z1140⟩,⟨(R u109 Z2116 109),(R (R (R Z5555 u56 56) u102 102) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,(R (R Z6334 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z354,Z4162,(R (R (R Z7454 u16 16) u80 80) u108 108),Z354⟩,⟨(R u92 (R u91 Z1391 91) 92),(R (R (R Z5038 u56 56) u76 76) u120 120),(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,⟨(R u45 Z2299 45),Z5774,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,Z6490,Z3205,Z3205⟩⟩,⟨⟨Z521,Z4402,Z7626,Z521⟩,⟨(R Z1628 u28 28),(R Z5202 u84 84),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨Z2469,Z6018,Z2469,Z2469⟩,⟨Z3437,Z6680,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,(R (R Z7068 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z985 u84 84),Z4690,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5421,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z2662 124),Z6210,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z244,(R (R Z3958 u56 56) u120 120),Z7367,Z244⟩,⟨Z1180,(R Z4831 u90 90),Z1180,Z1180⟩,⟨Z2170,(R (R Z5603 u90 90) u96 96),Z2170,Z2170⟩,⟨Z2989,(R Z6374 u108 108),Z2989,Z2989⟩⟩,⟨⟨Z383,(R Z4219 u102 102),(R (R (R Z7471 u16 16) u80 80) u108 108),Z383⟩,⟨(R u29 Z1474 29),(R (R Z5069 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R (R (R Z5812 u56 56) u102 102) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3261,Z6562,Z3261,Z3261⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4450 u90 90),Z7737,(R (R Z588 u16 16) u28 28)⟩,⟨Z1730,(R Z5242 u90 90),Z1730,Z1730⟩,⟨(R u113 Z2506 113),Z6052,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,(R (R Z6783 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z7138 u108 108),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4730,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1989 39),(R Z5463 u96 96),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2753,Z6262,Z2753,Z2753⟩⟩,⟨⟨Z285,(R Z4062 u76 76),(R (R Z7407 u16 16) u80 80),Z285⟩,⟨Z1203,(R (R Z4912 u76 76) u102 102),Z1203,Z1203⟩,⟨Z2199,(R (R (R Z5639 u56 56) u90 90) u120 120),Z2199,Z2199⟩,⟨(R u124 (R u91 Z3032 91) 124),Z6414,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4254 u84 84),(R (R Z7488 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),Z5114,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z5907,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z6598,Z3320,Z3320⟩⟩,⟨⟨Z696,(R (R (R Z4537 u56 56) u96 96) u120 120),(R Z7779 u108 108),Z696⟩,⟨(R u39 Z1783 39),Z5302,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2524 49),Z6090,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3545,Z6813,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,Z6877,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4605 u56 56) u102 102) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,(R (R Z5342 u84 84) u90 90),Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R Z6142 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z146,Z3845,(R Z7258 u108 108),Z146⟩,⟨Z1124,(R (R Z4764 u56 56) u120 120),Z1124,Z1124⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z5516 u90 90),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6316 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z331,(R Z4118 u76 76),(R (R Z7432 u16 16) u80 80),Z331⟩,⟨(R u29 Z1273 29),(R (R Z4989 u76 76) u90 90),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2251,(R (R (R Z5739 u56 56) u96 96) u120 120),Z2251,Z2251⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6466 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z503,Z4342,Z7570,Z503⟩,⟨(R u29 Z1556 29),Z5178,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z5992,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3385,(R Z6651 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R (R Z6945 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z931 u84 84) u90 90),Z4667,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1854,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3876,(R (R Z7305 u16 16) u80 80),(R Z189 u76 76)⟩,⟨Z1145,(R (R Z4790 u84 84) u102 102),Z1145,Z1145⟩,⟨Z2138,(R (R Z5568 u56 56) u120 120),Z2138,Z2138⟩,⟨Z2964,(R (R Z6339 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z360,(R (R Z4174 u56 56) u120 120),(R (R Z7458 u16 16) u80 80),Z360⟩,⟨(R u92 (R u91 Z1395 91) 92),(R Z5045 u76 76),(R u92 (R u91 Z1395 91) 92),(R u92 (R u91 Z1395 91) 92)⟩,⟨(R u45 Z2312 45),Z5781,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,Z6540,Z3209,Z3209⟩⟩,⟨⟨Z551,Z4414,(R Z7653 u108 108),Z551⟩,⟨(R (R Z1632 u16 16) u28 28),(R Z5213 u102 102),(R (R Z1632 u16 16) u28 28),(R (R Z1632 u16 16) u28 28)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6026,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3454,Z6708,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R (R Z7073 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z995,(R (R Z4695 u56 56) u120 120),Z995,Z995⟩,⟨Z1934,Z5430,Z1934,Z1934⟩,⟨(R u49 Z2682 49),Z6224,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z261,(R Z4000 u90 90),(R Z7380 u108 108),Z261⟩,⟨Z1184,(R (R (R Z4855 u56 56) u96 96) u120 120),Z1184,Z1184⟩,⟨Z2182,(R (R Z5608 u90 90) u102 102),Z2182,Z2182⟩,⟨Z3016,Z6384,Z3016,Z3016⟩⟩,⟨⟨Z391,Z4230,(R (R Z7475 u16 16) u80 80),Z391⟩,⟨(R u29 Z1483 29),(R Z5078 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,(R (R Z5843 u56 56) u120 120),Z2329,Z2329⟩,⟨Z3268,(R Z6574 u108 108),Z3268,Z3268⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4455 u56 56) u90 90) u120 120),(R Z7748 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1736,(R Z5262 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6064,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,(R (R Z6787 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R (R Z7188 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u93 Z1088 93),(R Z4734 u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1999 39),(R Z5474 u102 102),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2769,Z6272,Z2769,Z2769⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4079 u76 76) u96 96),(R (R Z7413 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1209,(R (R Z4928 u76 76) u102 102),Z1209,Z1209⟩,⟨Z2209,(R Z5645 u90 90),Z2209,Z2209⟩,⟨Z3037,(R Z6424 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4270 u84 84) u96 96),Z7500,(R u65 Z447 65)⟩,⟨Z1500,(R Z5126 u90 90),Z1500,Z1500⟩,⟨(R u109 Z2365 109),Z5954,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3327,Z6606,Z3327,Z3327⟩⟩,⟨⟨(R Z720 u80 80),(R Z4547 u96 96),(R Z7797 u108 108),(R Z720 u80 80)⟩,⟨Z1801,Z5312,Z1801,Z1801⟩,⟨(R u49 Z2528 49),Z6102,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3551,Z6828,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z6917 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4615 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1832,(R (R (R (R Z5348 u56 56) u84 84) u90 90) u120 120),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6150,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z158,Z3852,(R Z7272 u108 108),Z158⟩,⟨Z1132,Z4769,Z1132,Z1132⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5536 u96 96),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u49 Z2895 49),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z343,Z4134,(R (R (R Z7446 u16 16) u80 80) u108 108),Z343⟩,⟨Z1327,(R (R (R (R Z5008 u56 56) u76 76) u96 96) u120 120),Z1327,Z1327⟩,⟨Z2260,(R Z5746 u96 96),Z2260,Z2260⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6474,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4354 u56 56) u120 120),(R Z7598 u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨(R u29 Z1569 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,(R Z6002 u108 108),Z2435,Z2435⟩,⟨Z3399,Z6658,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3712,(R Z6975 u108 108),Z35⟩,⟨Z936,Z4672,Z936,Z936⟩,⟨Z1863,(R (R (R (R Z5386 u56 56) u84 84) u102 102) u120 120),Z1863,Z1863⟩,⟨Z2626,Z6194,Z2626,Z2626⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3880,(R Z7313 u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨Z1154,(R Z4802 u96 96),Z1154,Z1154⟩,⟨Z2151,(R (R Z5577 u56 56) u120 120),Z2151,Z2151⟩,⟨(R Z2970 u60 60),(R (R Z6347 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z369,Z4186,(R (R Z7462 u16 16) u80 80),Z369⟩,⟨(R u91 Z1406 91),(R (R (R Z5053 u56 56) u76 76) u120 120),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2316 109),(R Z5797 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3235,Z6546,Z3235,Z3235⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4427 u90 90) u96 96),Z7661,(R u91 Z557 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5221,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z6034,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,(R (R Z6749 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R (R Z7077 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1002,Z4706,Z1002,Z1002⟩,⟨Z1943,(R Z5437 u90 90),Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6238,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z267,Z4026,(R (R Z7398 u16 16) u80 80),Z267⟩,⟨Z1193,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1193,Z1193⟩,⟨(R Z2186 u108 108),(R (R Z5618 u90 90) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3023 u27 27) u60 60),Z6392,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4239 u56 56) u120 120),(R (R Z7479 u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1487 93),(R (R (R Z5084 u56 56) u84 84) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3291 124),Z6582,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4467 u90 90),(R Z7753 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1759 u102 102),(R (R Z5273 u56 56) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2514 113),(R Z6074 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R (R Z6791 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3797,(R (R Z7193 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1107,(R Z4744 u76 76),Z1107,Z1107⟩,⟨(R u39 Z2003 39),(R Z5479 u102 102),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6284,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4087 u76 76) u102 102),(R (R Z7417 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1218,(R (R (R (R Z4948 u56 56) u76 76) u84 84) u120 120),Z1218,Z1218⟩,⟨Z2230,(R (R (R Z5713 u56 56) u96 96) u120 120),Z2230,Z2230⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6432,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z465,(R Z4288 u84 84),Z7511,Z465⟩,⟨(R u29 Z1504 29),(R Z5147 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5962,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3337,Z6618,Z3337,Z3337⟩⟩,⟨⟨(R Z746 u16 16),(R Z4553 u102 102),Z7803,(R Z746 u16 16)⟩,⟨Z1815,(R Z5320 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2532 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,Z6848,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R (R Z6936 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z894,Z4650,Z894,Z894⟩,⟨Z1836,(R (R Z5367 u84 84) u96 96),Z1836,Z1836⟩,⟨(R u49 Z2590 49),Z6158,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z163,Z3856,(R (R Z7295 u16 16) u80 80),Z163⟩,⟨Z1136,(R (R Z4780 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u45 Z2095 45),(R Z5542 u102 102),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2921 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4148 u96 96),(R (R Z7450 u16 16) u80 80),(R Z350 u103 103)⟩,⟨(R Z1333 u28 28),(R (R Z5023 u76 76) u102 102),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2267 u60 60),(R (R (R Z5757 u56 56) u102 102) u120 120),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3181,Z6482,Z3181,Z3181⟩⟩,⟨⟨Z513,Z4382,(R Z7616 u108 108),Z513⟩,⟨(R u93 Z1593 93),(R Z5194 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2458 u16 16),Z6010,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3427,Z6668,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R Z7009 u108 108),(R u1 Z39 1)⟩,⟨(R Z960 u27 27),(R (R Z4679 u56 56) u120 120),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1868 u108 108),(R (R (R Z5408 u56 56) u84 84) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2651 u56 56),Z6202,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,Z7335,(R u65 Z221 65)⟩,⟨Z1172,(R (R Z4822 u56 56) u120 120),Z1172,Z1172⟩,⟨Z2158,Z5586,Z2158,Z2158⟩,⟨Z2978,Z6354,Z2978,Z2978⟩⟩,⟨⟨(R Z378 u16 16),Z4196,(R (R Z7467 u16 16) u80 80),(R Z378 u16 16)⟩,⟨(R u29 Z1470 29),(R Z5060 u90 90),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R Z5802 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3246,Z6554,Z3246,Z3246⟩⟩,⟨⟨Z569,(R (R Z4435 u90 90) u102 102),Z7677,Z569⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5231 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2498 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3465,Z6771,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,Z7091,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R (R Z4717 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1949,(R (R Z5455 u96 96) u102 102),Z1949,Z1949⟩,⟨Z2742,Z6248,Z2742,Z2742⟩⟩,⟨⟨Z275,(R (R Z4036 u56 56) u120 120),(R (R Z7403 u16 16) u80 80),Z275⟩,⟨Z1198,(R (R Z4894 u56 56) u120 120),Z1198,Z1198⟩,⟨Z2192,(R (R Z5623 u90 90) u102 102),Z2192,Z2192⟩,⟨(R u124 Z3028 124),Z6402,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4248,(R (R Z7483 u16 16) u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1492 93),Z5096,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R (R Z5871 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3314 u96 96) u120 120),Z6590,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4527 u96 96),Z7775,(R Z692 u16 16)⟩,⟨(R Z1763 u102 102),(R Z5283 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2518 113),Z6082,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3533,Z6801,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R (R Z7197 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1113,(R Z4750 u76 76),Z1113,Z1113⟩,⟨(R u39 Z2034 39),Z5497,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2787,(R (R Z6296 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z308,(R Z4098 u76 76),(R (R Z7422 u16 16) u80 80),Z308⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z4962 u56 56) u76 76) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R Z2238 u108 108),(R (R (R (R Z5721 u56 56) u96 96) u102 102) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3089 124),Z6440,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z472,(R (R (R Z4300 u56 56) u84 84) u120 120),(R Z7546 u108 108),Z472⟩,⟨(R u29 Z1509 29),(R Z5158 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3353,(R Z6636 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z768,(R (R Z4575 u56 56) u120 120),(R Z7830 u108 108),Z768⟩,⟨Z1820,(R (R Z5329 u84 84) u96 96),Z1820,Z1820⟩,⟨(R u113 Z2552 113),Z6120,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,Z6852,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z6864 u108 108),(R u1 Z8 1)⟩,⟨Z776,(R Z4596 u102 102),Z776,Z776⟩,⟨Z1825,(R Z5335 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6134,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3830,Z7248,(R u65 Z130 65)⟩,⟨Z1120,(R Z4757 u96 96),Z1120,Z1120⟩,⟨Z2048,(R (R Z5505 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2831,(R (R Z6310 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z321,(R (R (R Z4107 u56 56) u76 76) u120 120),(R (R Z7428 u16 16) u80 80),Z321⟩,⟨Z1254,(R Z4977 u76 76),Z1254,Z1254⟩,⟨Z2244,(R (R (R Z5734 u56 56) u96 96) u120 120),Z2244,Z2244⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6458,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z481,Z4331,Z7556,Z481⟩,⟨(R (R Z1552 u90 90) u96 96),Z5172,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u109 Z2409 109),Z5982,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3373,(R Z6646 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3682,(R (R Z6941 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z908,(R (R Z4659 u56 56) u120 120),Z908,Z908⟩,⟨Z1848,(R (R Z5373 u84 84) u102 102),Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z6170,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z174,Z3873,(R (R Z7301 u16 16) u80 80),Z174⟩,⟨Z1142,(R (R Z4786 u84 84) u90 90),Z1142,Z1142⟩,⟨(R u109 Z2122 109),(R Z5557 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2952,(R (R Z6335 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z356,Z4166,(R (R Z7455 u16 16) u80 80),Z356⟩,⟨(R u92 (R u91 Z1392 91) 92),(R Z5041 u76 76),(R u92 (R u91 Z1392 91) 92),(R u92 (R u91 Z1392 91) 92)⟩,⟨(R u45 Z2302 45),(R (R Z5775 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3206,Z6534,Z3206,Z3206⟩⟩,⟨⟨Z530,(R (R Z4406 u56 56) u120 120),Z7631,Z530⟩,⟨(R (R Z1629 u16 16) u28 28),(R (R (R Z5204 u56 56) u84 84) u120 120),(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,⟨Z2475,Z6020,Z2475,Z2475⟩,⟨Z3439,Z6692,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R (R Z7069 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z990,Z4691,Z990,Z990⟩,⟨(R u109 Z1917 109),(R Z5422 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2668 124),Z6216,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z247,(R (R Z3959 u56 56) u120 120),(R Z7370 u108 108),Z247⟩,⟨Z1181,(R (R (R Z4834 u56 56) u90 90) u120 120),Z1181,Z1181⟩,⟨Z2171,(R (R (R (R Z5604 u56 56) u90 90) u96 96) u120 120),Z2171,Z2171⟩,⟨(R Z2997 u90 90),(R Z6376 u108 108),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z385,(R Z4220 u102 102),(R (R (R Z7472 u16 16) u80 80) u108 108),Z385⟩,⟨(R u29 Z1475 29),(R Z5074 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,Z6564,Z3263,Z3263⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4451 u90 90),Z7740,(R (R Z590 u16 16) u28 28)⟩,⟨Z1733,(R (R (R Z5243 u56 56) u90 90) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z6054,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,(R (R Z6784 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,Z7148,(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4731,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1994 39),(R Z5464 u102 102),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2754,(R Z6266 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z287,(R Z4068 u76 76),(R (R Z7409 u16 16) u80 80),Z287⟩,⟨Z1204,(R (R (R Z4917 u56 56) u76 76) u120 120),Z1204,Z1204⟩,⟨Z2203,(R Z5641 u90 90),Z2203,Z2203⟩,⟨(R u124 Z3033 124),Z6416,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4256 u84 84),Z7489,(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),(R (R Z5116 u90 90) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z5919,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3321,Z6600,Z3321,Z3321⟩⟩,⟨⟨Z714,(R (R (R Z4538 u56 56) u96 96) u120 120),Z7782,Z714⟩,⟨Z1789,(R (R Z5303 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6092,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3546,Z6816,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,Z6884,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4606 u56 56) u102 102) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1829,(R (R (R Z5343 u84 84) u90 90) u102 102),Z1829,Z1829⟩,⟨(R u49 Z2577 49),(R Z6144 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z147,Z3847,Z7259,Z147⟩,⟨Z1125,Z4766,Z1125,Z1125⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z5517 u56 56) u90 90) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6318 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z332,(R Z4120 u76 76),(R (R Z7433 u16 16) u80 80),Z332⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R (R Z5003 u76 76) u96 96) u102 102),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2253,(R Z5741 u96 96),Z2253,Z2253⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6468 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4343,Z7572,(R (R Z506 u76 76) u90 90)⟩,⟨(R u29 Z1557 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z5994,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3393,(R Z6652 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,Z6946,(R u65 Z31 65)⟩,⟨(R Z932 u84 84),Z4668,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1856,(R Z5380 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6178,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3877,(R (R Z7306 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1146,(R Z4792 u84 84),Z1146,Z1146⟩,⟨Z2145,(R (R Z5573 u56 56) u120 120),Z2145,Z2145⟩,⟨Z2965,(R (R Z6340 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z363,(R (R Z4175 u56 56) u120 120),(R (R Z7459 u16 16) u80 80),Z363⟩,⟨(R u92 (R u91 Z1396 91) 92),(R Z5046 u76 76),(R u92 (R u91 Z1396 91) 92),(R u92 (R u91 Z1396 91) 92)⟩,⟨(R u109 Z2313 109),(R (R Z5784 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R Z6541 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z554 91),Z4416,Z7656,(R u91 Z554 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5216,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2485 u80 80),Z6028,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3455,(R (R Z6716 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R (R Z7074 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z996,(R (R Z4696 u56 56) u120 120),Z996,Z996⟩,⟨Z1936,(R (R Z5432 u90 90) u96 96),Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6226,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z262,(R Z4007 u96 96),Z7386,Z262⟩,⟨Z1186,Z4861,Z1186,Z1186⟩,⟨(R Z2183 u108 108),(R Z5611 u90 90),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3020 u60 60),Z6386,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z392,Z4231,(R (R Z7476 u16 16) u80 80),Z392⟩,⟨(R u93 Z1484 93),(R (R Z5079 u84 84) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),(R (R Z5848 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3274,(R Z6576 u108 108),Z3274,Z3274⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4456 u56 56) u90 90) u120 120),(R Z7749 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1737,(R (R (R Z5264 u56 56) u96 96) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z6066,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R (R Z6788 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R (R Z7189 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1095,(R (R Z4735 u76 76) u84 84),Z1095,Z1095⟩,⟨(R u39 Z2000 39),(R Z5475 u102 102),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2778,Z6276,Z2778,Z2778⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4080 u76 76) u96 96),(R (R Z7414 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1212,(R (R (R Z4933 u56 56) u76 76) u120 120),Z1212,Z1212⟩,⟨Z2210,(R Z5646 u90 90),Z2210,Z2210⟩,⟨Z3042,Z6426,Z3042,Z3042⟩⟩,⟨⟨Z455,(R Z4276 u84 84),(R Z7505 u108 108),Z455⟩,⟨(R u29 Z1501 29),(R (R Z5139 u96 96) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u102 102),Z5956,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3328,Z6610,Z3328,Z3328⟩⟩,⟨⟨(R Z721 u80 80),(R Z4548 u96 96),(R Z7798 u108 108),(R Z721 u80 80)⟩,⟨(R Z1812 u103 103),(R Z5313 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),Z6106,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3564,Z6840,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R (R Z6932 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4616 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R (R Z5363 u84 84) u96 96),Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6152,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z159,Z3853,Z7286,Z159⟩,⟨Z1133,(R Z4771 u90 90),Z1133,Z1133⟩,⟨Z2083,(R Z5537 u96 96),Z2083,Z2083⟩,⟨(R u49 Z2902 49),(R (R (R Z6323 u16 16) u80 80) u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z347,Z4136,(R (R Z7447 u16 16) u80 80),Z347⟩,⟨(R Z1328 u28 28),(R (R Z5011 u76 76) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2263 u60 60),(R (R (R Z5748 u56 56) u96 96) u120 120),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3158,Z6476,Z3158,Z3158⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4355 u56 56) u120 120),Z7606,(R Z510 u90 90)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5188 u56 56) u120 120),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2452,(R Z6004 u108 108),Z2452,Z2452⟩,⟨Z3413,Z6660,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R Z6994 u108 108),(R u1 Z36 1)⟩,⟨(R Z957 u27 27),Z4674,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1865 u108 108),(R (R (R Z5399 u56 56) u84 84) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2628,Z6196,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3881,Z7318,(R u1 Z195 1)⟩,⟨Z1155,(R Z4804 u102 102),Z1155,Z1155⟩,⟨Z2152,Z5580,Z2152,Z2152⟩,⟨Z2971,(R (R Z6348 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨Z372,Z4188,(R (R Z7463 u16 16) u80 80),Z372⟩,⟨(R u91 Z1412 91),(R Z5056 u76 76),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2317 109),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z6548,Z3237,Z3237⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4428 u90 90) u96 96),Z7663,(R u91 Z558 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5224 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2493 49),Z6036,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3462,Z6756,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R (R Z7078 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1005,(R (R Z4714 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1945,(R (R (R Z5439 u56 56) u90 90) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2726 113),Z6242,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z268,Z4030,(R (R Z7399 u16 16) u80 80),Z268⟩,⟨Z1195,(R Z4875 u102 102),Z1195,Z1195⟩,⟨Z2187,(R (R Z5619 u90 90) u102 102),Z2187,Z2187⟩,⟨(R (R Z3024 u27 27) u60 60),Z6394,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4240 u56 56) u120 120),(R (R Z7480 u16 16) u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5086 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3293,Z6584,Z3293,Z3293⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4515 u96 96),(R Z7769 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1760 u102 102),(R Z5278 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2515 113),(R Z6076 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,(R (R Z6792 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R (R Z7194 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1108,(R Z4745 u76 76),Z1108,Z1108⟩,⟨Z2030,(R Z5480 u102 102),Z2030,Z2030⟩,⟨(R (R Z2784 u102 102) u120 120),Z6286,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z300,(R Z4094 u76 76),(R (R Z7418 u16 16) u80 80),Z300⟩,⟨(R Z1224 u56 56),(R (R Z4957 u76 76) u102 102),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2235,(R (R Z5718 u96 96) u102 102),Z2235,Z2235⟩,⟨(R u124 Z3083 124),Z6434,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z466,(R Z4290 u84 84),(R Z7532 u108 108),Z466⟩,⟨(R u29 Z1506 29),(R Z5148 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z5964,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,Z6620,Z3339,Z3339⟩⟩,⟨⟨(R Z747 u16 16),(R Z4555 u102 102),(R Z7818 u108 108),(R Z747 u16 16)⟩,⟨(R Z1817 u103 103),(R Z5322 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),Z6114,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3591,(R Z6849 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R (R Z6937 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z904,Z4651,Z904,Z904⟩,⟨Z1837,(R (R Z5368 u84 84) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6160,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z164,Z3857,(R (R Z7297 u16 16) u80 80),Z164⟩,⟨Z1137,Z4782,Z1137,Z1137⟩,⟨(R u45 Z2096 45),(R (R Z5547 u56 56) u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2927 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4152,(R (R Z7451 u16 16) u80 80),(R Z351 u103 103)⟩,⟨(R u92 (R u91 Z1388 91) 92),(R (R (R (R Z5025 u56 56) u76 76) u102 102) u120 120),(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,⟨(R Z2268 u60 60),Z5768,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3182,Z6484,Z3182,Z3182⟩⟩,⟨⟨Z516,(R Z4386 u102 102),(R Z7617 u108 108),Z516⟩,⟨(R u93 Z1594 93),(R (R Z5195 u84 84) u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2459 u16 16),Z6012,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3432,Z6672,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3721,(R Z7021 u108 108),(R u1 Z40 1)⟩,⟨(R Z962 u27 27),(R (R Z4680 u56 56) u120 120),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1869 u108 108),(R (R (R Z5413 u56 56) u84 84) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2652 u60 60),Z6204,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R Z7355 u108 108),(R u65 Z227 65)⟩,⟨Z1175,Z4825,Z1175,Z1175⟩,⟨Z2159,(R (R (R Z5599 u90 90) u96 96) u102 102),Z2159,Z2159⟩,⟨(R u124 Z2983 124),Z6362,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4202 u90 90),(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z379 u16 16)⟩,⟨(R u29 Z1471 29),(R Z5062 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,Z6556,Z3258,Z3258⟩⟩,⟨⟨Z574,(R Z4442 u90 90),Z7686,Z574⟩,⟨Z1712,Z5234,Z1712,Z1712⟩,⟨(R u49 Z2500 49),Z6046,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3467,(R (R Z6779 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z7099,Z88⟩,⟨(R u29 Z1050 29),(R (R Z4718 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u39 Z1983 39),(R Z5459 u96 96),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2744,Z6254,Z2744,Z2744⟩⟩,⟨⟨Z276,(R Z4050 u76 76),(R (R (R Z7404 u16 16) u80 80) u108 108),Z276⟩,⟨Z1199,(R (R Z4899 u56 56) u120 120),Z1199,Z1199⟩,⟨Z2194,(R Z5632 u90 90),Z2194,Z2194⟩,⟨(R u124 (R u91 Z3029 91) 124),Z6404,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4250,(R (R Z7484 u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z5875,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3317,Z6592,Z3317,Z3317⟩⟩,⟨⟨(R Z693 u16 16),(R Z4528 u96 96),(R Z7776 u108 108),(R Z693 u16 16)⟩,⟨Z1765,(R Z5284 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6084,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3536,Z6806,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R (R Z7198 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1114,Z4751,Z1114,Z1114⟩,⟨(R u39 Z2039 39),(R (R Z5499 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u39 Z2801 39),(R (R Z6298 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4099 u76 76),(R (R Z7424 u16 16) u80 80),(R u39 Z309 39)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4965 u76 76),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2239 u108 108),(R (R Z5723 u96 96) u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z6442,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z473,Z4314,(R Z7547 u108 108),Z473⟩,⟨(R u29 Z1510 29),(R Z5159 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),Z5974,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3355,(R Z6638 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4576 u56 56) u120 120),Z7836,(R Z771 u80 80)⟩,⟨Z1821,(R Z5330 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z6122,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3616,(R Z6856 u108 108),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39141 ok39141)
