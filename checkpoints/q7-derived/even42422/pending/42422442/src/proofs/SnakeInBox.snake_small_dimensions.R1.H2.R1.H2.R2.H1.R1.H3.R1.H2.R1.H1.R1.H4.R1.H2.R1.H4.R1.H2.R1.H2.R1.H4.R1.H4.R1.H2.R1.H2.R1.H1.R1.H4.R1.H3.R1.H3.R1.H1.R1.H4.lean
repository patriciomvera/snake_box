import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s33858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 9076861041537218084932) (lf 57349)) (node (lf 84122774184073) (lf 783718703803252752) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 11275305032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 936838890701586468) (lf 1827037) (lf 1827037))) (node (node (lf 9740205143286557491204) (lf 3408207) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466531) (lf 92369178066968) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 98964368588852) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 1071964473856475204) (lf 7852630117) (lf 7852630117))) (node (node (lf 81604190059559036492267526) (lf 3506559) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15772016811) (lf 819740898383806492) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 747682759421771784) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7231952416195958210572) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 13087604860) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308936883) (lf 100062001020958) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 1130511268139532302) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443580633) (lf 8707908120375079010326) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1335435) (lf 3326247) (lf 1335435) (lf 1335435)) (node (lf 237595) (lf 783705506442493968) (lf 237595) (lf 237595)) (node (lf 12416639129) (lf 819749696624312364) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 936839992360697894) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3473755) (lf 1006739467) (lf 1006739467)) (node (lf 8412526040113757855906) (lf 918817891968090136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940561512800755716) (lf 117653516124224) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074085041038983332) (lf 1044953871208480856) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898505) (lf 89620398800920) (lf 44531361898505) (lf 44531361898505)) (node (lf 90673421238057828838834188) (lf 918820092333621276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 1071941932593037320) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906709713) (lf 7231862345302922264590) (lf 15906709713) (lf 15906709713))) (node (node (lf 7822230220957885309060) (lf 112163272884288) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64324987297813) (lf 963882476215304222) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 85222083657748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14020088513050138345532) (lf 8707800041680603316260) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 8117414155484147122316) (lf 79171280240656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 954857685445673004) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 138002668585008) (lf 8523620447) (lf 8523620447))) (node (node (lf 42334217674757) (lf 3228009) (lf 42334217674757) (lf 42334217674757)) (node (lf 127005875364007) (lf 774704900767727644) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028805) (lf 8322285632) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 1130534364192292972) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697043081) (lf 107212853477404) (lf 114908697043081) (lf 114908697043081)) (node (lf 61026184060943) (lf 11275304990) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 137998104920076) (lf 1712209) (lf 1712209)) (node (lf 16443662549) (lf 8560262105793049591822) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615582834823) (lf 116561319559252) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759956) (lf 819749701456150572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1130538756333289492) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326211) (lf 8707908129171172032550) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 4362313745) (lf 819738698689265688) (lf 4362313745) (lf 4362313745)) (node (lf 4094074925) (lf 918829987938271278) (lf 4094074925) (lf 4094074925)) (node (lf 13060808272824844976162) (lf 1130517868027969592) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 112711552868493) (lf 3342711) (lf 112711552868493) (lf 112711552868493)) (node (lf 828755251310133384) (lf 92369446240284) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 8456732768) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908905) (lf 1044909887320358920) (lf 1908905) (lf 1908905))) (node (node (lf 15944596496403) (lf 13087244318) (lf 15944596496403) (lf 15944596496403)) (node (lf 1071961176664260750) (lf 95662343831582) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470512451469814947858) (lf 1107970729880502284) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577781943) (lf 9076861015148939018260) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910025) (lf 702640711539064848) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123407855638) (lf 98967321804852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332377) (lf 1062934734277804054) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260685) (lf 7674728341350577111096) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 9002983999846767853648) (lf 155659)) (node (lf 119307280507017) (lf 92368640999440) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558553) (lf 11275305056) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 1130531060825522212) (lf 1810587) (lf 1810587))) (node (node (lf 92918464454791) (lf 3277139) (lf 92918464454791) (lf 92918464454791)) (node (lf 10773348923200854310916) (lf 774702705234247704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592313) (lf 100060390490166) (lf 4362592313) (lf 4362592313)) (node (lf 7852564517) (lf 972891879123910736) (lf 7852564517) (lf 7852564517))) (node (node (lf 79174434898054) (lf 774708755769425936) (lf 79174434898054) (lf 79174434898054)) (node (lf 26941055131661) (lf 918820090991345692) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 828747552714588168) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438291503) (lf 8707745985290935238668) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525703317) (lf 810742501865848876) (lf 117108525703317) (lf 117108525703317)) (node (lf 8929043885775664726162) (lf 116553870213150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 1130522263255973902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1908921) (lf 936838887815643172) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 1269899) (lf 819734301314039824) (lf 1269899) (lf 1269899)) (node (lf 12416524441) (lf 963864884029161516) (lf 12416524441) (lf 12416524441)) (node (lf 6241820749) (lf 1130531060959739942) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 1368103) (lf 83571205734424) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839618) (lf 954875276826345536) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 860263) (lf 1130534362850115672) (lf 860263) (lf 860263))) (node (node (lf 1140957193) (lf 89620398997528) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 963856088607408156) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1107970729612066824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1990771) (lf 8781388847497343172622) (lf 1990771) (lf 1990771))) (node (node (lf 30238650343447) (lf 10939531328) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025196665124454420) (lf 963886874261880862) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 1130511268542185492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 8560262117887677497380) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074117765) (lf 3277113) (lf 11074117765) (lf 11074117765)) (node (lf 2080612377) (lf 963849491537641488) (lf 2080612377) (lf 2080612377)) (node (lf 2056383) (lf 810743594733699118) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 138004279394352) (lf 6376054815) (lf 6376054815))) (node (node (lf 81000834017446539126980612) (lf 3195245) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322021408760414342) (lf 85766202179612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416009) (lf 116554675683400) (lf 5436416009) (lf 5436416009)) (node (lf 1621353597059760200) (lf 1108015261108060268) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114358941237388) (lf 107213926793246) (lf 114358941237388) (lf 114358941237388)) (node (lf 61026049777679) (lf 819749693805658142) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 1130511268005314572) (lf 6510223433) (lf 6510223433)) (node (lf 16443416757) (lf 7674584206371291693076) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782145159) (lf 6420151563962208682000) (lf 118209782145159) (lf 118209782145159)) (node (lf 1499191) (lf 963864889532268588) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1130494776001740822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 936856480001851440) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 6509764625) (lf 954846689523646488) (lf 6509764625) (lf 6509764625)) (node (lf 8389107741) (lf 95665968119854) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 1130533261190987832) (lf 1876163) (lf 1876163))) (node (node (lf 6346382602072256233604) (lf 3375485) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936279962468488) (lf 6420241642551826022428) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5167996939) (lf 130852286586990) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 7969876220142187741192) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004497941) (lf 107214062026798) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941189365777) (lf 95663954444318) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309215443) (lf 698140415144149006) (lf 16309215443) (lf 16309215443)) (node (lf 16577896681) (lf 936831191234248726) (lf 16577896681) (lf 16577896681))) (node (node (lf 48929945346057) (lf 783705503086919696) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 963870387090407478) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210304249880) (lf 1130537656955863062) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195157) (lf 9002893914660080746552) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 8781695132953935151192) (lf 1204357)) (node (lf 119309428007061) (lf 6641602564839673528336) (lf 119309428007061) (lf 119309428007061)) (node (lf 1405154423445291032) (lf 7527055302971760164908) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1826971) (lf 1130534359360454692) (lf 1826971) (lf 1826971))) (node (node (lf 92919001325701) (lf 3424597) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119098552453) (lf 810731500642664472) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 100063880151094) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1062963871671484496) (lf 15638241477) (lf 15638241477))) (node (node (lf 95667109314694) (lf 963849490866135056) (lf 95667109314694) (lf 95667109314694)) (node (lf 33538393350181) (lf 85770228989980) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114897932) (lf 936833943771676680) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877742) (lf 8707908114877520871436) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626117) (lf 918828892922937388) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864371) (lf 8456241182) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307530389) (lf 1071941932995690510) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056315) (lf 7969822192339821985828) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (node (lf 6241361933) (lf 918813493921579024) (lf 6241361933) (lf 6241361933)) (node (lf 516123) (lf 918828887084433452) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 1130534359494672422) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 83569326751768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 112158642372672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1130533264412213352) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398541) (lf 774708756574732316) (lf 44533509398541) (lf 44533509398541)) (node (lf 1062952877763674252) (lf 95668786282526) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436432399) (lf 1130484879725854732) (lf 5436432399) (lf 5436432399)) (node (lf 16443662547) (lf 828740400520232974) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832446984211) (lf 112161125400648) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916265447589) (lf 117654187327518) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401623) (lf 1130522263658627092) (lf 5973401623) (lf 5973401623)) (node (lf 3187075) (lf 972868784883105830) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 2080579601) (lf 6346382606463792283672) (lf 2080579601) (lf 2080579601)) (node (lf 1400987) (lf 95662343979054) (lf 1400987) (lf 1400987)) (node (lf 1827030) (lf 138004682096688) (lf 1827030) (lf 1827030))) (node (node (lf 112709673787531) (lf 3482023) (lf 112709673787531) (lf 112709673787531)) (node (lf 128104447402149) (lf 963856087935860764) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852101) (lf 954875277631717452) (lf 48933703852101) (lf 48933703852101)) (node (lf 197919140266056) (lf 1130537662861443182) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1543675923) (lf 13086752798) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943849737030778894) (lf 954857684640038942) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395921) (lf 1130522263121756172) (lf 53331750395921) (lf 53331750395921)) (node (lf 65428660084791) (lf 9002839851673342902292) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7896026202252887867526) (lf 7822104113566684741648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 95668786495534) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 882790749182656534) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 1098986069003108400) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 10134610055) (lf 10134610055)) (node (lf 10625756967207314849808) (lf 83571339673624) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 103915929829532) (lf 98960878862388) (lf 103915929829532) (lf 103915929829532)) (node (lf 1892547) (lf 936856485035114564) (lf 1892547) (lf 1892547))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3020251147) (lf 7527046286976412385308) (lf 3020251147) (lf 3020251147)) (node (lf 1053954476615417994) (lf 698136016694919176) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 8560262102494514708488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83417800140907063963435012) (lf 11275624512) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1369121227842879504) (lf 918833285130780702) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 738668412469018638) (lf 1744981) (lf 1744981)) (node (lf 2023641) (lf 7969822184643240591382) (lf 2023641) (lf 2023641))) (node (node (lf 5972893717) (lf 79169669283856) (lf 5972893717) (lf 5972893717)) (node (lf 100617327796375) (lf 116559507521600) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368537) (lf 90170355744804) (lf 14564368537) (lf 14564368537)) (node (lf 3277079) (lf 9076861034940148318264) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 9076870070726705397868) (lf 1204359)) (node (lf 972878684850667668) (lf 774698307187736592) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974297) (lf 7527082324569524437036) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056395) (lf 137999849750566) (lf 2056395) (lf 2056395))) (node (node (lf 756683911430455428) (lf 3277145) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 125905424130181) (lf 819738699897421848) (lf 125905424130181) (lf 125905424130181)) (node (lf 55531042086981) (lf 963870384137617462) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 1098992668690514000) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854093) (lf 774708756306296856) (lf 26939175854093) (lf 26939175854093)) (node (lf 59926403915789) (lf 963856087936204828) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 1044920334828765192) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958121) (lf 6051207674188580175886) (lf 1958121) (lf 1958121))) (node (node (lf 7822122132367603810436) (lf 918841538044854318) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538930286613) (lf 6443040798) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311307415701) (lf 738675560972320788) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 8560172045895129923620) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (node (lf 846763051944411276) (lf 79173159223312) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 7822338316140471222316) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 138001057775664) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217674763) (lf 3309923) (lf 42334217674763) (lf 42334217674763)) (node (lf 100616656707719) (lf 963853889584152600) (lf 100616656707719) (lf 100616656707719)) (node (lf 712711) (lf 116556688949312) (lf 712711) (lf 712711)) (node (lf 16040927463) (lf 1130537662458789992) (lf 16040927463) (lf 16040927463))) (node (node (lf 5436219409) (lf 107212853215260) (lf 5436219409) (lf 5436219409)) (node (lf 26941189349391) (lf 112161460944926) (lf 26941189349391) (lf 26941189349391)) (node (lf 909387) (lf 1130493675819008012) (lf 909387) (lf 909387)) (node (lf 68727329300533) (lf 8560172033800502018062) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 84023517546404981246148614) (lf 10939531336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 8456503326) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376054807) (lf 1071941933398343700) (lf 6376054807) (lf 6376054807)) (node (lf 3260675) (lf 8707745999584586399782) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1543577607) (lf 1543577607)) (node (lf 6509813777) (lf 92369177526296) (lf 6509813777) (lf 6509813777)) (node (lf 1548349) (lf 95663954591790) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 138005219033136) (lf 843877) (lf 843877))) (node (node (lf 95117487743109) (lf 3162487) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716168319113) (lf 774711505353801756) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 963886874932985940) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257833) (lf 7674476113383164837896) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013707411) (lf 116561319460894) (lf 12013707411) (lf 12013707411)) (node (lf 131404458745999) (lf 94566456066078) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027423888) (lf 1130533258238197772) (lf 14027423888) (lf 14027423888)) (node (lf 13798700558169410289718) (lf 8560262109091584475156) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1677910037) (lf 756690508969115664) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 98967321313332) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 972862741730230294) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457291) (lf 1062968266563715120) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1122313) (lf 3440973) (lf 1122313) (lf 1122313)) (node (lf 352291) (lf 92369177804824) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 918833285130944564) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 1044942876092203076) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080514063) (lf 3383707) (lf 2080514063) (lf 2080514063)) (node (lf 11745468587) (lf 783712103512260636) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 698140414741495816) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 7674584201973245181964) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980840616371656237060) (lf 112163273637964) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3691421747) (lf 98964502642718) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 85221681004558) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577667257) (lf 8707745990788493377558) (lf 16577667257) (lf 16577667257))) (node (node (lf 3825410057) (lf 79171279896592) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361651925158) (lf 112161460944968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 882795697320525860) (lf 778323) (lf 778323)) (node (lf 3359007) (lf 8707836088069808390212) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 8560262142076933308496) (lf 155653)) (node (lf 101715094462613) (lf 810740301567524880) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 112161461108812) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1130517866685792292) (lf 1810643) (lf 1810643))) (node (node (lf 9740205143287027277830) (lf 3457359) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351717) (lf 774702703086764056) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 98964502806580) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 1130534361507938372) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387275) (lf 3539327) (lf 96216999387275) (lf 96216999387275)) (node (lf 8633859947400709554314) (lf 7896026204447548293148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 1130494775062216712) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735147) (lf 7674728317161321299980) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108525670547) (lf 13087604862) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 100063880069150) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 936833944174329870) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443580601) (lf 9076861016248450646038) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597579) (lf 3326251) (lf 1597579) (lf 1597579)) (node (lf 253979) (lf 810727102059282448) (lf 253979) (lf 253979)) (node (lf 101716973658265) (lf 94562832351276) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321741) (lf 1130517866820010022) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885787659) (lf 3490139) (lf 2885787659) (lf 2885787659)) (node (lf 8412490009117514285188) (lf 954846689523925016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565910847266820) (lf 6443040832) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892455) (lf 1130531064315183192) (lf 1892455) (lf 1892455))) (node (node (lf 3288473615) (lf 954852741401444376) (lf 3288473615) (lf 3288473615)) (node (lf 95119232770189) (lf 918820094212669468) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 1130534357481406472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941713) (lf 7674584203072756809742) (lf 1941713) (lf 1941713))) (node (node (lf 1237015) (lf 116561319460928) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 112156629106718) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 137998641790996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 114852565098911132447113276) (lf 8781587017975575740452) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 2080563215) (lf 7822338300747308433424) (lf 2080563215) (lf 2080563215)) (node (lf 1564851) (lf 963864884700430380) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 118757658394672) (lf 6510338079) (lf 6510338079))) (node (node (lf 42334217805837) (lf 3260777) (lf 42334217805837) (lf 42334217805837)) (node (lf 6715398561535624495238) (lf 783712100156686364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899512329) (lf 8456503360) (lf 4899512329) (lf 4899512329)) (node (lf 16577781927) (lf 1099008061853302892) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724123619464) (lf 11275624478) (lf 79724123619464) (lf 79724123619464)) (node (lf 25841409253391) (lf 11275321374) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 828747552983023628) (lf 5436448841) (lf 5436448841)) (node (lf 16443662517) (lf 8781623034677966864398) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879239) (lf 117660831187030) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002839869819446395028) (lf 94569274802220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 738675561106538518) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 9076861025044543668262) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122887) (lf 3227973) (lf 122887) (lf 122887)) (node (lf 6509797393) (lf 83567178924056) (lf 6509797393) (lf 6509797393)) (node (lf 4094074909) (lf 954858784957300782) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 1130522266074546232) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279962468516) (lf 92369446305820) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745161) (lf 137998641618964) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 7231952413996934955016) (lf 7449976939) (lf 7449976939))) (node (node (lf 29138736029715) (lf 94569275613228) (lf 29138736029715) (lf 29138736029715)) (node (lf 1071961176664227982) (lf 918829986595848222) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 1130538755796418572) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 7674584207470803320854) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410071) (lf 702640713149677584) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 98967321821236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972287513) (lf 1130533258909286422) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 7969876246530466807864) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 9518673074317735018500) (lf 3178789) (lf 9076770976141740277840) (lf 9518673074317735018500)) (node (lf 119309428007063) (lf 918826692624613392) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953542169) (lf 11275321440) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 1062939682415673380) (lf 1827027) (lf 1827027))) (node (node (lf 92919001325703) (lf 3342675) (lf 92919001325703) (lf 92919001325703)) (node (lf 10773348927598900822020) (lf 783709902341521432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362543153) (lf 918834384642506806) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 1130522267685158992) (lf 6778560549) (lf 6778560549))) (node (node (lf 783705509597364358) (lf 783715955024183312) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 59926672416811) (lf 954848888547180572) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827885064449117683724) (lf 1130504670667014152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 8707800028486463782924) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516071190661) (lf 107213926957100) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 117653516058654) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 1044920335231418382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1777849) (lf 972867685371478052) (lf 1777849) (lf 1777849)))) (node (node (node (lf 872488965) (lf 3359023) (lf 872488965) (lf 872488965)) (node (lf 1286173) (lf 7896026197850478526480) (lf 1286173) (lf 1286173)) (node (lf 499763) (lf 94564442964012) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 1062940781927301158) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 10846928735012479320070) (lf 83571339952152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 954875284410613892) (lf 963882476215304256) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274535) (lf 1130537661385048152) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 107212585041944) (lf 26939175837705) (lf 26939175837705)) (node (lf 846771849111306380) (lf 85770229252124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 1130538755527983112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 9002749776382260445198) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836387863) (lf 13087014976) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593222676) (lf 116554675683358) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 936833944576983060) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544365527102) (lf 8707836070477622345764) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 2080612369) (lf 79173159485456) (lf 2080612369) (lf 2080612369)) (node (lf 1466539) (lf 810743596881182766) (lf 1466539) (lf 1466539)) (node (lf 1040479) (lf 129752774836272) (lf 1040479) (lf 1040479))) (node (node (lf 81000834017453136398098436) (lf 3244397) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8486322024707295297670) (lf 85766739050524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159881) (lf 117654187327560) (lf 7047159881) (lf 7047159881)) (node (lf 197919140266084) (lf 1108015258960576620) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 114358941237384) (lf 107214463729694) (lf 114358941237384) (lf 114358941237384)) (node (lf 91276186993368266130636814) (lf 94562295316510) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223377) (lf 936833944040112140) (lf 6510223377) (lf 6510223377)) (node (lf 1103514964915290292) (lf 936830091722620948) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 819738705199775878) (lf 6715299469142098378768) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772796967) (lf 94569275064364) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108004270019068054) (lf 85222217875478) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3547567) (lf 972885277557686320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (node (lf 6510092313) (lf 963853888912605208) (lf 6510092313) (lf 6510092313)) (node (lf 12685058221) (lf 7822239241346715402292) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 1130534360702631992) (lf 1876131) (lf 1876131))) (node (node (lf 7526974222789667537028) (lf 3391869) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044936279962452104) (lf 6641602571436743295004) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 614411) (lf 138005084799003) (lf 614411) (lf 614411)) (node (lf 9224444023324234301610) (lf 8560172030501967134728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190542357) (lf 98967321215011) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622097) (lf 95665833492510) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430134419) (lf 1130485979371716622) (lf 14430134419) (lf 14430134419)) (node (lf 16577896665) (lf 972859988790083606) (lf 16577896665) (lf 16577896665))) (node (node (lf 48932092846103) (lf 810727101253795856) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107859607) (lf 100066833203254) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 1130538756467507222) (lf 14564384981) (lf 14564384981)) (node (lf 3277077) (lf 7969930289725995352120) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 9076861052532334362712) (lf 1335429)) (node (lf 119309428007049) (lf 774698305040252944) (lf 119309428007049) (lf 119309428007049)) (node (lf 1405158271937331224) (lf 783720899605282860) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1728715) (lf 1130537657895387172) (lf 1728715) (lf 1728715))) (node (node (lf 92919001391241) (lf 3424599) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905692598437) (lf 7896017195049270280216) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 100062001168438) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1130533262801600592) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 878287699444989976) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 85770363207708) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1130517864806744072) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960233) (lf 9076861010750892507148) (lf 16040960233) (lf 16040960233))) (node (node (lf 117108525670533) (lf 918841537910636588) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140480991253) (lf 112155286896670) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 1130534357884059662) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024123) (lf 8560118002699601379364) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1409392645) (lf 1409392645)) (node (lf 85837127663780156267462668) (lf 954842291477413904) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 954857684640268332) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 1130537658029604902) (lf 8389369885) (lf 8389369885))) (node (node (lf 15944059559947) (lf 3162467) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617059377319) (lf 7822338305145354944536) (lf 100617059377319) (lf 100617059377319)) (node (lf 712777) (lf 963886874261880896) (lf 712777) (lf 712777)) (node (lf 974951) (lf 1071984265065775208) (lf 974951) (lf 974951))) (node (node (lf 3288473609) (lf 878296495806578716) (lf 3288473609) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 100066832859166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 909393) (lf 698140415009931276) (lf 909393) (lf 909393)) (node (lf 9224480056519836713138) (lf 972855590743572494) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 112163272884296) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 117656066375710) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151127) (lf 1044920335634071572) (lf 5839151127) (lf 5839151127)) (node (lf 3195139) (lf 7231952430489609371686) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362330137) (lf 702645109048705048) (lf 4362330137) (lf 4362330137)) (node (lf 2056363) (lf 918829986595995694) (lf 2056363) (lf 2056363)) (node (lf 6510338137) (lf 134150821412912) (lf 6510338137) (lf 6510338137))) (node (node (lf 95118293049483) (lf 3195253) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716168335497) (lf 85768349663260) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 963882476886474828) (lf 57729796874309) (lf 57729796874309)) (node (lf 197919140249672) (lf 1130538762373087342) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 3422740499) (lf 10939334686) (lf 3422740499) (lf 3422740499)) (node (lf 131403384971431) (lf 963864884028997662) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750363153) (lf 1044920335097200652) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975162423) (lf 7969876226739257507860) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 963870386017198214) (lf 7895891089861657165840) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 65424767508519) (lf 963865989043896366) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 1130511268676403222) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 972891874627551280) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (node (lf 10625756967207180632080) (lf 774711505085366296) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 4362592311) (lf 918833285130879028) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 1130517868833275972) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980976582788) (lf 3506557) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7181017131) (lf 774704904257503260) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 1130481580922486792) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 8707908112678497615880) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 83418980732527781374738436) (lf 13087604800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369129474381430800) (lf 954862082686615582) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48933972369477) (lf 1130493675953225742) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023609) (lf 8560117995003019984918) (lf 2023609) (lf 2023609))) (node (node (lf 31337759285257) (lf 918813493921300496) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 117659019165760) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311374647448) (lf 137999715532836) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326231) (lf 7969930296323065118788) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 9076897092324469669996) (lf 1335431)) (node (lf 972878684850667656) (lf 783705504295010320) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416639157) (lf 7822230229749414133804) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 1130504672680280102) (lf 1663131) (lf 1663131))) (node (node (lf 756688309476966532) (lf 3359067) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 99517413499013) (lf 7896026202248525037592) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128261) (lf 100064014630966) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 1130537660848177232) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898509) (lf 878296495538143256) (lf 44531361898509) (lf 44531361898509)) (node (lf 90671650296583557193433100) (lf 85768350007324) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 1130531058946473992) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927441) (lf 6125057700878335901710) (lf 16040927441) (lf 16040927441))) (node (node (lf 7822230220957885309074) (lf 107214463828020) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638464533) (lf 8322088990) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 1130493676355878932) (lf 134704738771093) (lf 134704738771093)) (node (lf 14020088513050675347548) (lf 8707745998485074772004) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 990878240020267148) (lf 79173293441040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 918828888426643500) (lf 1548467) (lf 1548467)) (node (lf 121510263619740) (lf 107762541953072) (lf 121510263619740) (lf 121510263619740))) (node (node (lf 24740957921293) (lf 3342691) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875314855) (lf 83571205996568) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468229559387750406) (lf 117654187327552) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16577798375) (lf 1108013062084804712) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 89620667236380) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189316623) (lf 116559507521566) (lf 26941189316623) (lf 26941189316623)) (node (lf 909407) (lf 747682759690207244) (lf 909407) (lf 909407)) (node (lf 68727329169461) (lf 8707745986390446866446) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84023517546408279848181766) (lf 13087014984) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702322458773) (lf 8456732702) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667543) (lf 1130534358286712852) (lf 7986667543) (lf 7986667543)) (node (lf 3285391) (lf 7969930279830390702118) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 6510092319) (lf 774702701744472088) (lf 6510092319) (lf 6510092319)) (node (lf 4362575925) (lf 95665833639982) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 882806692436803640) (lf 942181) (lf 942181))) (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 128105521160357) (lf 783718704608559132) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 116556554829908) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908965) (lf 7674584199774221926408) (lf 1908965) (lf 1908965))) (node (node (lf 14161207443) (lf 117660831105054) (lf 14161207443) (lf 14161207443)) (node (lf 855780147877691534) (lf 810743593928343582) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 1071941932861472780) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 9002983966861419020308) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 6346382602065745772560) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 98967321378868) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 1130522263792844822) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 1071975465952673840) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9739988966106397196292) (lf 3457357) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351843) (lf 92369177870360) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 954862082686779444) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 1130531062973005892) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 11611234443) (lf 810733699129049116) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710733) (lf 1130485978969063432) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676909) (lf 7969732107153134878732) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321931657363) (lf 117660831776854) (lf 86321931657363) (lf 86321931657363)) (node (lf 7717953587) (lf 100059853537310) (lf 7717953587) (lf 7717953587)) (node (lf 64327135158293) (lf 137998239137806) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007273) (lf 7969930271034297679894) (lf 2007273) (lf 2007273))) (node (node (lf 5972893705) (lf 79173158944784) (lf 5972893705) (lf 5972893705)) (node (lf 9076653869361651925142) (lf 116559507521608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 1130511269615927332) (lf 778315) (lf 778315)) (node (lf 3408159) (lf 8781623064364780814404) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 8707836094666878156880) (lf 286725)) (node (lf 119307280507029) (lf 819747500822282256) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558581) (lf 116559507619924) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 1130522264732368932) (lf 1810635) (lf 1810635))) (node (node (lf 9740205143287027277828) (lf 3539279) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10773132750418740527108) (lf 774702703623634968) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341855) (lf 7822338320538517733428) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 1130537660042870852) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387271) (lf 13087604771) (lf 96216999387271) (lf 96216999387271)) (node (lf 1417261) (lf 819740900531290140) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 85221278351368) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324271) (lf 7969876222341210996748) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321931657349) (lf 783720904101576748) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308953267) (lf 4832362526) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 1130517865209397262) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443449529) (lf 7674593222366639472676) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1597587) (lf 3375405) (lf 1597587) (lf 1597587)) (node (lf 1286299) (lf 810727102596153360) (lf 1286299) (lf 1286299)) (node (lf 12416622761) (lf 918828887084367916) (lf 12416622761) (lf 12416622761)) (node (lf 8389402717) (lf 1130522264866586662) (lf 8389402717) (lf 8389402717))) (node (node (lf 80396297311661228071944203) (lf 3539291) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8412526037914533249156) (lf 963853888912883736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565911115702276) (lf 8322089024) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449944167) (lf 1062968269717995608) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435957263) (lf 954870333587488792) (lf 5435957263) (lf 5435957263)) (node (lf 103915460010125) (lf 954848889352650780) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1098963530357309448) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908945) (lf 7969732108252646506510) (lf 1908945) (lf 1908945))) (node (node (lf 17044108140563) (lf 117660831105088) (lf 17044108140563) (lf 17044108140563)) (node (lf 93091568025198314593337380) (lf 112158508154910) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 1130504671472320532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529118) (lf 9002947946860493013028) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221568645) (lf 3178809) (lf 13221568645) (lf 13221568645)) (node (lf 4228112407) (lf 918813495263854608) (lf 4228112407) (lf 4228112407)) (node (lf 1564843) (lf 94566322274348) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 138003205521456) (lf 778327) (lf 778327))) (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707362447522) (lf 810733698323562524) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5973352521) (lf 8456732736) (lf 5973352521) (lf 5973352521)) (node (lf 1108016365787996326) (lf 1130537662727225452) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 936828446616682632) (lf 13087604766) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 61026049810471) (lf 783720896249823262) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223437) (lf 1130504670935449612) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 8707908115977032499214) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782161559) (lf 5756068777307456864272) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 94569274867756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568621101266) (lf 1130493676490096662) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3449251) (lf 882806686598234160) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 2617434119) (lf 2617434119)) (node (lf 6510092317) (lf 83567715794968) (lf 6510092317) (lf 6510092317)) (node (lf 8389107765) (lf 963865984212058158) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 1130531062167699512) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044928033423917192) (lf 918826693429919772) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 10402881584) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8560117987306438590472) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509587) (lf 107213927809068) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959233624260750) (lf 954858784151683102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 698139315632504846) (lf 16309199059) (lf 16309199059)) (node (lf 1112522164304265398) (lf 7969732112650693017622) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972893719) (lf 92368640655376) (lf 5972893719) (lf 5972893719)) (node (lf 101717107957927) (lf 100066832941110) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287234073) (lf 1071941933532561430) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 8560172056890246201400) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 9076861048134287851600) (lf 1106053)) (node (lf 101715094446217) (lf 92368641196048) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511056563710617616408) (lf 783720897457799212) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827019) (lf 1130533259848810532) (lf 1827019) (lf 1827019))) (node (node (lf 84122371432581) (lf 3375445) (lf 84122371432581) (lf 84122371432581)) (node (lf 88255274414894044026257412) (lf 783709904489005080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 954863182198341686) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1044949473161969744) (lf 15906709733) (lf 15906709733))) (node (node (lf 95667176464522) (lf 878297594512916496) (lf 95667176464522) (lf 95667176464522)) (node (lf 24741897609229) (lf 963856087936139292) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 882790748243132424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 8560262104693537964044) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108257235077) (lf 94568939323436) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638579237) (lf 6442975262) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 1130531059349127182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15638143161) (lf 7231952429390097743908) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1409359877) (lf 3408175) (lf 1409359877) (lf 1409359877)) (node (lf 1946329101) (lf 819734303461523472) (lf 1946329101) (lf 1946329101)) (node (lf 499739) (lf 94566322012204) (lf 499739) (lf 499739)) (node (lf 6241820701) (lf 1130533259983028262) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 10847144907794593103878) (lf 954846689523990552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026932878448541828) (lf 112156629106752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986864231) (lf 1130538760896692312) (lf 7986864231) (lf 7986864231))) (node (node (lf 3288473613) (lf 107212852936732) (lf 3288473613) (lf 3288473613)) (node (lf 1062952877763674276) (lf 85770363469852) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 698136016963354636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679251) (lf 9076536752677232869390) (lf 7852679251) (lf 7852679251))) (node (node (lf 47832447000599) (lf 13087244352) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 116556554731550) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1130517865612050452) (lf 1761367) (lf 1761367)) (node (lf 115457101795695841518534718) (lf 8707908128071660404772) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 11074183301) (lf 11074183301)) (node (lf 4362330141) (lf 79173293703184) (lf 4362330141) (lf 4362330141)) (node (lf 1466523) (lf 819750793988456494) (lf 1466523) (lf 1466523)) (node (lf 778271) (lf 138004547862576) (lf 778271) (lf 778271))) (node (node (lf 86321394720907) (lf 3309933) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716168335525) (lf 918820090991067164) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973286921) (lf 8322285640) (lf 5973286921) (lf 5973286921)) (node (lf 1621353597059760200) (lf 1130538762238869612) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114358941221000) (lf 4295254046) (lf 114358941221000) (lf 114358941221000)) (node (lf 91277957943850287122169894) (lf 94562832187422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 1130517865075179532) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1098959680723877908) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 684626312492679184) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 65424767508531) (lf 819750800967778350) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568621101206) (lf 137998776008726) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3178761) (lf 1044942872669356080) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (node (lf 6510092305) (lf 83569326407704) (lf 6510092305) (lf 6510092305)) (node (lf 12685058205) (lf 7896026217641687826484) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 1130537659237564472) (lf 1925351) (lf 1925351))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 774704902110019612) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 698134917183275016) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 7969930263337716285448) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 98967322124340) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605713) (lf 98960341893150) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309182611) (lf 738668406630473742) (lf 16309182611) (lf 16309182611)) (node (lf 16577896633) (lf 1044917583901753366) (lf 16577896633) (lf 16577896633))) (node (node (lf 1677893641) (lf 819734300642754576) (lf 1677893641) (lf 1677893641)) (node (lf 135802102669479) (lf 11274879040) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764505) (lf 747687708499165220) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162391) (lf 8781623057767711047736) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 9076870059731589120088) (lf 1597573)) (node (lf 828746454143238280) (lf 774698305577123856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1405158271937314840) (lf 810742495222071340) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056403) (lf 1130538757407031332) (lf 2056403) (lf 2056403))) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517145063557) (lf 810731502253277208) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 918834385984782390) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1071971070926241872) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 89620398456856) (lf 9346855575561) (lf 9346855575561)) (node (lf 59926672416805) (lf 918820090991411228) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 972862740790706184) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 6051198666989325418510) (lf 1958125) (lf 1958125))) (node (node (lf 117110136348821) (lf 94568939520044) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987412517) (lf 116553870278686) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510599237781) (lf 1130538755930636302) (lf 121510599237781) (lf 121510599237781)) (node (lf 1040507) (lf 7674728330355460833316) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 2483134469) (lf 2483134469)) (node (lf 103914386137229) (lf 963849490866372624) (lf 103914386137229) (lf 103914386137229)) (node (lf 352283) (lf 94564443029548) (lf 352283) (lf 352283)) (node (lf 14832804045) (lf 1130538757541249062) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957888523) (lf 3195235) (lf 24740957888523) (lf 24740957888523)) (node (lf 96218610196615) (lf 918817893310365720) (lf 96218610196615) (lf 96218610196615)) (node (lf 843849) (lf 116554675683392) (lf 843849) (lf 843849)) (node (lf 7986798631) (lf 1130534363923857512) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435957257) (lf 878297595318222876) (lf 5435957257) (lf 5435957257)) (node (lf 1062952877763625100) (lf 11274813470) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 663567) (lf 1130485979237498892) (lf 663567) (lf 663567)) (node (lf 2007157) (lf 7231952417295469838350) (lf 2007157) (lf 2007157))) (node (node (lf 84022336846697872777953286) (lf 117660831105096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025317) (lf 117656200593438) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003799) (lf 1130531059751780372) (lf 65426781003799) (lf 65426781003799)) (node (lf 3219847) (lf 7969876236634862157862) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 6509813785) (lf 7526974227183351070744) (lf 6509813785) (lf 6509813785)) (node (lf 2056347) (lf 954858784151830574) (lf 2056347) (lf 2056347)) (node (lf 6510288977) (lf 138005084799024) (lf 6510288977) (lf 6510288977))) (node (node (lf 112710479093899) (lf 3309941) (lf 112710479093899) (lf 112710479093899)) (node (lf 128105521160359) (lf 85770228711452) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 112158508318796) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908967) (lf 1130538762775740532) (lf 1908967) (lf 1908967))) (node (node (lf 5570224147) (lf 13086818334) (lf 5570224147) (lf 5570224147)) (node (lf 131404458746023) (lf 94564442800158) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396644407632368042000) (lf 1130531059214909452) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826975031351) (lf 8560172037099036901396) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870385950048390) (lf 684626314640162832) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 65424767508503) (lf 95668786692142) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603593) (lf 936833944711200790) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 1062963868517138480) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 303139) (lf 783718704340123672) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 98962489475124) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 972885282054144068) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 7181000715) (lf 783712101364776988) (lf 7181000715) (lf 7181000715)) (node (lf 44535388921925) (lf 698139315229851656) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726093) (lf 9076861008551869251592) (lf 15906726093) (lf 15906726093))) (node (node (lf 83418980840616371656237074) (lf 11275624520) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1369129474381414416) (lf 98962489376798) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 64327403610195) (lf 747682759824424974) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577798361) (lf 7969876227838769135638) (lf 16577798361) (lf 16577798361))) (node (node (lf 48929945329673) (lf 954842291477135376) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968320663) (lf 11275075648) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 828752501791981604) (lf 761931) (lf 761931)) (node (lf 3391773) (lf 8560226106682844512324) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 1597575) (lf 1597575)) (node (lf 972878684850651272) (lf 783705504831881232) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 810742497369554988) (lf 101717107875993) (lf 101717107875993)) (node (lf 9224371956932425629850) (lf 882796796832153638) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 756688309946753158) (lf 3391835) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 125906229502117) (lf 819738701508034584) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565911115726917) (lf 112155286896704) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443547813) (lf 1107999867945271376) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973577) (lf 89620398735384) (lf 1140973577) (lf 1140973577)) (node (lf 90673421238059478307651620) (lf 85770363273244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 1062934733338279944) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958097) (lf 738668407435853838) (lf 1958097) (lf 1958097))) (node (node (lf 7822230218758660702340) (lf 10939334720) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864357) (lf 8456306718) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 747682760227078164) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675347516) (lf 7969930278730879074340) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (node (lf 990895282651873428) (lf 918813493921644560) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 918828890305691692) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 138001863180336) (lf 6510338135) (lf 6510338135))) (node (node (lf 42333143965709) (lf 3178857) (lf 42333143965709) (lf 42333143965709)) (node (lf 127004935774343) (lf 83571340214296) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436416069) (lf 117656066375744) (lf 5436416069) (lf 5436416069)) (node (lf 15638257831) (lf 1130538761970434152) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059469) (lf 918841536836894748) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026184060967) (lf 117659019165726) (lf 61026184060967) (lf 61026184060967)) (node (lf 909327) (lf 1130494775330652172) (lf 909327) (lf 909327)) (node (lf 13724936101522781798484) (lf 7969930266636251168782) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 100615582834835) (lf 954875284275494988) (lf 100615582834835) (lf 100615582834835)) (node (lf 6936804533563976614036) (lf 783720904437121068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1098963531162615828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 8560262118987189125158) (lf 3293443) (lf 3293443)))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 4362313753) (lf 783709901133430808) (lf 4362313753) (lf 4362313753)) (node (lf 4362575917) (lf 95665967857710) (lf 4362575917) (lf 4362575917)) (node (lf 827427) (lf 1130511270958104632) (lf 827427) (lf 827427))) (node (node (lf 95118293082253) (lf 3277175) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447385737) (lf 810740302372831260) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333810761) (lf 116556689047636) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241449) (lf 882780298319101960) (lf 15638241449) (lf 15638241449))) (node (node (lf 7748434236364146507923) (lf 10939531294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176664260774) (lf 819750793317302302) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 16577880247) (lf 8707908119275567382548) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 6420169578360718196752) (lf 31337759301653) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 918833291304992820) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106505241) (lf 1044920335768289302) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 1062977062656868400) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760533807327459983364) (lf 3490125) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368227) (lf 954855490180513816) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 963869282075738164) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 1062957274601717828) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080497671) (lf 3441023) (lf 2080497671) (lf 2080497671)) (node (lf 15772000427) (lf 810733699665920028) (lf 15772000427) (lf 15772000427)) (node (lf 51132727140421) (lf 738675560167014408) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906480301) (lf 936825693676109836) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516071190675) (lf 11275624544) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 918834384642424862) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 1130504671069667342) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007257) (lf 8560226081394077073430) (lf 2007257) (lf 2007257))) (node (node (lf 5973155865) (lf 79173293162512) (lf 5973155865) (lf 5973155865)) (node (lf 9076626847213796245654) (lf 117659019165768) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 936838887815544859) (lf 680011) (lf 680011)) (node (lf 3440927) (lf 9076770969544670511172) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90119) (lf 3211553) (lf 8781623070961850581072) (lf 90119)) (node (lf 101715094462601) (lf 92368640933904) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813337) (lf 117659019247702) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 1044925283906158628) (lf 2056413) (lf 2056413))) (node (node (lf 84122371432583) (lf 3244369) (lf 84122371432583) (lf 84122371432583)) (node (lf 10773348927599370608674) (lf 7527046284777389129752) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 918833286473154612) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 1130538759554515012) (lf 7852564549) (lf 7852564549))) (node (node (lf 783705509597364358) (lf 107212047630352) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941055131685) (lf 85766739329052) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 137997836484616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 8560172032700990390284) (lf 8523735143) (lf 8523735143))) (node (node (lf 99516339658901) (lf 878297596391964716) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308920467) (lf 112155286831134) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 972862741193359374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1908953) (lf 7969741127546529169444) (lf 1908953) (lf 1908953)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269907) (lf 810727104206766096) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 954857684640202796) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 1044926383417786406) (lf 6510321693) (lf 6510321693))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 8412526040113556504708) (lf 83569326686232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 8456306752) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 1130533263338471512) (lf 7986815079) (lf 7986815079))) (node (node (lf 44533509398543) (lf 83569326448664) (lf 44533509398543) (lf 44533509398543)) (node (lf 130304812884133) (lf 954848891231698972) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 1130537656016338952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130857723298000) (lf 8560027918612425900046) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 17044108140551) (lf 6442975267) (lf 17044108140551) (lf 17044108140551)) (node (lf 93091568025198314593337364) (lf 112158642372638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 882790749048438804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529086) (lf 9076734923155465437220) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10000375941) (lf 3211577) (lf 10000375941) (lf 10000375941)) (node (lf 86441664369572064459407374) (lf 954842292282884112) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 94566456492076) (lf 1564827) (lf 1564827)) (node (lf 8523604055) (lf 127553751547952) (lf 8523604055) (lf 8523604055))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8486285992611741450374) (lf 819740897712521244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 112156629106760) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 1108015258624950299) (lf 1908841) (lf 1908841))) (node (node (lf 936828446616682632) (lf 94568939094046) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34637770711055) (lf 810742494416699422) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448785) (lf 882790748511567884) (lf 5436448785) (lf 5436448785)) (node (lf 16443547829) (lf 9076861011850404134926) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145171) (lf 684626310210977808) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 918828893258481708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917878962176150) (lf 747682760361295894) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3482023) (lf 936849882931986480) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 3293509) (lf 188423) (lf 188423)) (node (lf 4362280977) (lf 918817891967811608) (lf 4362280977) (lf 4362280977)) (node (lf 8389107757) (lf 95665833902126) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1062950677531951160) (lf 1990885) (lf 1990885))) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 8560118005452542083208) (lf 92369446502428) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 630859) (lf 129752774959212) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 7674728314962298044424) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801122323) (lf 95668787241006) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622125) (lf 963865983540641822) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1130484879860072462) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 882787994900496406) (lf 2023669) (lf 2023669))) (node (node (lf 31337759301641) (lf 774698303697960976) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091751) (lf 100066833006646) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691760790363645214744) (lf 1130534358420930582) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244303) (lf 8707746009480191049784) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 8707908156658962727000) (lf 1138821)) (node (lf 119307280490633) (lf 6420241635954756255760) (lf 119307280490633) (lf 119307280490633)) (node (lf 1405158271937331252) (lf 783720897994670124) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056415) (lf 1071946881670430756) (lf 2056415) (lf 2056415))) (node (node (lf 92918464454789) (lf 3391829) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517413531813) (lf 810731500105793560) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 100062001102902) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1130531063778312272) (lf 16443580645) (lf 16443580645))) (node (node (lf 95667176464518) (lf 107212047908880) (lf 95667176464518) (lf 95667176464518)) (node (lf 59926403964965) (lf 85768349941788) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939107644646129676) (lf 1130511267736879112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 8707836057283482812428) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136316053) (lf 107213927022636) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579221) (lf 8322023454) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400518164) (lf 1062934733740933134) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1108019664322756792) (lf 7674674287159932289060) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 2483101701) (lf 2483101701)) (node (lf 4093878285) (lf 79169669562384) (lf 4093878285) (lf 4093878285)) (node (lf 516147) (lf 94566456229932) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 1071947981182058534) (lf 8389369933) (lf 8389369933))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10847144912192639614982) (lf 963853888912949272) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026937276495052932) (lf 112158508154944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 909415) (lf 1062977065811017832) (lf 909415) (lf 909415))) (node (node (lf 5435957261) (lf 107213659275292) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 94569274638366) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 663627) (lf 698139315498287116) (lf 663627) (lf 663627)) (node (lf 16577896691) (lf 7969741115451901263886) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 112155286896675) (lf 30238650327059) (lf 30238650327059)) (node (lf 99517816152213) (lf 116556688949278) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986683991) (lf 972862741596012564) (lf 7986683991) (lf 7986683991)) (node (lf 3162371) (lf 9076861023945032040484) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 13221666949) (lf 13221666949)) (node (lf 6509813789) (lf 702645106767003672) (lf 6509813789) (lf 6509813789)) (node (lf 2056371) (lf 7896026214343152943150) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 130852286480432) (lf 8523603999) (lf 8523603999))) (node (node (lf 95117487743115) (lf 3285391) (lf 95117487743115) (lf 95117487743115)) (node (lf 92919941079177) (lf 954848888546902044) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047028745) (lf 8456503368) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 1099009161364930670) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1204243) (lf 10939269150) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169870) (lf 918828887084204062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388905489) (lf 972862741059141644) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975260727) (lf 8560117993903508357140) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 963870386017198226) (lf 684626313029550096) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 65425170178103) (lf 95668786429998) (lf 65425170178103) (lf 65425170178103)) (node (lf 1108007568553951382) (lf 1130504671606538262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211529) (lf 1062957271447273520) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (node (lf 10625612833327407104016) (lf 83571205455896) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 12684992669) (lf 819754094670823476) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 1130538758749208632) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980976582794) (lf 3441021) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154485291) (lf 774704902646890524) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1130480481410842632) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 8560226073697495678984) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46732801187861) (lf 100066833752118) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 98960878764062) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8929188018558074372242) (lf 738675560569667598) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023657) (lf 7674674279463350894614) (lf 2023657) (lf 2023657))) (node (node (lf 3825410069) (lf 79169132412944) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669463) (lf 112161460944960) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384921) (lf 1130494776941264932) (lf 14564384921) (lf 14564384921)) (node (lf 3211543) (lf 8707908139066776682552) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 9076861061328427384936) (lf 1138823)) (node (lf 972861642219094152) (lf 7527046280379342618640) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107974313) (lf 810742495758942252) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 91269867372582) (lf 1728667) (lf 1728667))) (node (node (lf 684626317392527492) (lf 3178841) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125906229469349) (lf 819738699360550936) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 963870382258569270) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1130534362313244752) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973581) (lf 107212584501272) (lf 1140973581) (lf 1140973581)) (node (lf 59926672416781) (lf 954848888547246108) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 1130522262853320712) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960209) (lf 6789068429939049660430) (lf 16040960209) (lf 16040960209))) (node (node (lf 6641530511650192507012) (lf 107214061240366) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987412501) (lf 117653516124190) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 1130485979774369812) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056435) (lf 7969876235535350530084) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 4630618117) (lf 4630618117)) (node (lf 121506572181645) (lf 79171280175120) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558540946620442) (lf 94566456295468) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 101165472088112) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143932939) (lf 3260771) (lf 42333143932939) (lf 42333143932939)) (node (lf 127005338443943) (lf 954846690329395224) (lf 127005338443943) (lf 127005338443943)) (node (lf 598023) (lf 116556554731584) (lf 598023) (lf 598023)) (node (lf 843815) (lf 1099005862830047336) (lf 843815) (lf 843815))) (node (node (lf 44533509398537) (lf 85766202220572) (lf 44533509398537) (lf 44533509398537)) (node (lf 1433647) (lf 11274879006) (lf 1433647) (lf 1433647)) (node (lf 7449747471) (lf 738675560435449868) (lf 7449747471) (lf 7449747471)) (node (lf 68727329415221) (lf 7969876223440722624526) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 84023517438318590189256710) (lf 6443040803) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702591025301) (lf 8322285598) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986733143) (lf 1062934734143586324) (lf 7986733143) (lf 7986733143)) (node (lf 3227907) (lf 8560172046994641551398) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 4362330129) (lf 702645111196188696) (lf 4362330129) (lf 4362330129)) (node (lf 9224227824150015983770) (lf 963865983540789294) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 135250333057072) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 86321394720901) (lf 3342709) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104447402121) (lf 85770362929180) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 112158642536524) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257833) (lf 630578717843881992) (lf 15638257833) (lf 15638257833))) (node (node (lf 10134659219) (lf 112163272884254) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 94566321848350) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 1062934733606715404) (lf 14027432081) (lf 14027432081)) (node (lf 13798732086116386390070) (lf 8707745989688981749780) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1253401) (lf 702640708720492560) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 819754099502661684) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603545) (lf 1130517865746268182) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326217) (lf 1044953867785797680) (lf 3326217) (lf 3326217)))) (node (node (node (lf 747680011046158471) (lf 3391821) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 319523) (lf 810740302104395800) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 98964502741044) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 1130522266879852612) (lf 1876069) (lf 1876069))) (node (node (lf 25840603766799) (lf 3359103) (lf 25840603766799) (lf 25840603766799)) (node (lf 90068884478223274941366282) (lf 783712101901647900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710789) (lf 1130484879457419272) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726061) (lf 6051171644292049518604) (lf 15906726061) (lf 15906726061))) (node (node (lf 83418980840614172431630340) (lf 13087604808) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 98964368424990) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 1130494775464869902) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577798329) (lf 8560172038198548529174) (lf 16577798329) (lf 16577798329))) (node (node (lf 48932092846101) (lf 963849490866094096) (lf 48932092846101) (lf 48932092846101)) (node (lf 7010591510958326464662) (lf 11275305024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 1130504672546062372) (lf 761883) (lf 761883)) (node (lf 3490077) (lf 8560262135479863541828) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 1269787) (lf 7895990169053459496976) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 819749694476828716) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 1130511269750145062) (lf 1810525) (lf 1810525))) (node (node (lf 756688309946753156) (lf 3440987) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 6641602578041397330052) (lf 83567716073496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953868503918762827780) (lf 116553870278720) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15369543845) (lf 1130538760359821392) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854089) (lf 107212584779800) (lf 26939175854089) (lf 26939175854089)) (node (lf 90673421238059478307651596) (lf 7822338307344378200092) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629957) (lf 1130533257969762312) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941737) (lf 6789140487533087719438) (lf 1941737) (lf 1941737))) (node (node (lf 7822230220957683957892) (lf 13086818368) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864341) (lf 954875276826345502) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1130494775867523092) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675216444) (lf 8560226089090658467876) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 990895282651873420) (lf 963849490866438160) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 918828890439909420) (lf 1548443) (lf 1548443)) (node (lf 794719) (lf 114359611818032) (lf 794719) (lf 794719))) (node (node (lf 42334217707533) (lf 3211625) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617059360903) (lf 92369445961756) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973286981) (lf 117656200593472) (lf 5973286981) (lf 5973286981)) (node (lf 16577847527) (lf 1071986464089030764) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697059465) (lf 89620667432988) (lf 114908697059465) (lf 114908697059465)) (node (lf 34637904994319) (lf 11275075614) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920488879407054862) (lf 85221546786828) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13724904574675183108148) (lf 8560226076996030562318) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118207768879251) (lf 963886881576763476) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 810742502201393196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 1130537656821645332) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 8781623047872106397734) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1543626759) (lf 1543626759)) (node (lf 6509797401) (lf 810731499300306968) (lf 6509797401) (lf 6509797401)) (node (lf 8389140541) (lf 95663954657326) (lf 8389140541) (lf 8389140541)) (node (lf 843811) (lf 936849887965347896) (lf 843811) (lf 843811))) (node (node (lf 112710479126669) (lf 3309943) (lf 112710479126669) (lf 112710479126669)) (node (lf 128105521160329) (lf 819747501627588636) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852041) (lf 117656200675414) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241449) (lf 936823494652854280) (lf 15638241449) (lf 15638241449))) (node (node (lf 1220629) (lf 13087014942) (lf 1220629) (lf 1220629)) (node (lf 1071952929991475342) (lf 95661806960670) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5704933395) (lf 1098963530625744908) (lf 5704933395) (lf 5704933395)) (node (lf 16577781975) (lf 9003074038853966594068) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346069) (lf 702640711002193936) (lf 48929945346069) (lf 48929945346069)) (node (lf 93696104730989123407855654) (lf 98967321575476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 1130531059885998102) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 1108015258624950320) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3359055) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400995) (lf 963862689435271192) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 98962489540660) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 1130533261996294212) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154370575) (lf 3473791) (lf 3154370575) (lf 3154370575)) (node (lf 11745452171) (lf 810733701276532764) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 1130493675550572552) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 972854491231944716) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108257235091) (lf 13087604832) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170899) (lf 954863182198259742) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 882790748645785614) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007225) (lf 8560262110191096102934) (lf 2007225) (lf 2007225))) (node (node (lf 48932092846089) (lf 774711504548495376) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651826838) (lf 11275075656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 936838892849070116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473695) (lf 8707908145663846449220) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p33858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1adc15750a78d7a429a8b7c5710b32128c7ca516d80ba45a403f87d5114e207c3eb885510ea09dc35b87751f4e44d41578f6307920f4c8b6820b1f1d45a60148031005a45a28b6c6b70fae215443a916b897616b40e751699e923e542cc848f0d2212ba871c27703ce0f448718082a2cb0cec1565149a2ca1ddc8a45167866e04428a4cf9d00ba3e9c8b0886b11ca1f348a45165a2ca3e1435b82771f3a01747c781ff01061f5c3ea8855114e21d440f916109760abc1568fa70b5a0f2419b8f89067a453c7d151659f3a09f435e916505aa429c1648f6307da16c40f485cb084229fa8b2cf9d00ba3e3c0ff80830fae215443a8f9d22c2458e3b78fa6a2c31acc2d784baa27744ec410512387a20e7c2089122a2bf003400e869b0b2e12ba8aec5990331456e832886ca2b3215443a51578b360edc0ce5155914e207a8a9d14d2269454633c86cea29f1afc3b285c18ce61c422dfc5c10b7e18728a6c6cf229742f445e514983f6020a305c33d05591736343857d0945172e2e5860b0b99451e397869b0ce945162bf84a2a2871a6c2cb90c8a05f123c81751418d4e1cac2dd8758a27f0784040513d87b6448a89dc855118e1b2a88fc4bb036e447c438513983d244de2d88aaea26b1acc2dd84baa267445402e88c5010244c645387d4a25f08241ffc06d01350ff61fe844307fd44b601f813b220542c613a90b0a24709dc891512b84ee0cec15681011036236c3f35129802200340e55127801a0732892c277055a438404051238d560194157512184ee05440ee83d1055e06e440e911f919e1fc21e3c2df01390f0e1e3843b0785074e0c486370b49073e0e98019039d1d5e353867b0e561b2445e88e511b21d5a88ec27b00920a7a88dc157032d44663c9862f017e1444378831f222f23c4414c8d11051445635486cea2271a7c15345938b261872888c0a701d1443e24383f6a21b055c0e65027869e1e548135091a1221052885c855118d0a2613a803506320a22884c157033920563678275063200d440a5107832a0f02882c0a7020d440e05380eca203029c01350c5886e431447442678306099a87fc27d21fb1b0c16550fb9206214e21b885d10a543e61f088fd1087238c42142678c6e407a128c25104ce09b412c8a6284cf09445368257154d0946128826904ce2e3211fc225047d43de05380eaa1eb08a411280eaa1e7159439948d391ce234a878c0a7021143be13f82fb004d43b61e982aea1d7006c33a50e980d212ea873c37d08ad439613e86c10ce9438e15790e1821e1f3286fc1490139437603f880d901a436e47387cea1b3230486bc8db1069435636682ad21a7043c45e483191ca20c2868c07f219f21ac47287cca19b39b41cd8dbea19723bc448c8e3112143262478045095d431e02784aea18b23e442550c388ea1232860c45f0f3942fe312879aa17b239443550bb84ea0a223cec7930f3942e60368096a16f04a409a81331df942d612189e48f371e4c3cd47318f2e1cc2859c67d09a61282398c7310c3942c61cd867f00720a2a857c67d09ae1b3a208c411102e239442245f582ae0662079c4e70c461422077c0ef001e03ca288c4670de21e82285c50b0bea14420d0c6210bbe195a0cdc19b0022068204fc27b00861a741da82d90549027604f800d013942b6036809ca157013c25547b580161ed43d950a991ee22a2853c27d07d60b5416450a58cfe0a22851c6bd05911eee35286d08f63211442487b10f76236446187590cb61b3a83dc00120f542861c28456a13f18d4294509d86fa0fe284dc04f033942668408846a12f007c0e6509591ca22f2849c15703a14246461908f919e2122846c48f04f60144013508b8ac61872844c5710bcd147e34b851f0961421e84386ce91ab0be419547e991ce1fa23dfc7bf11a936466c98d910c39421e84088bea10b1a7c02884aca107229c433508191ce203283fc15908ad41f60ab804d0776067240ac8c705121f0e3e18814815f08a4057507b8cfa1b3c83cd05f094540ae00f81d4910740ac44150778d860b2283ac27d059541ce0ab81caa0e311bc11e506f89de02ba836c1930306009a0c6c17f031a009a835c2f906c108f631b823ca0d30614013506790c61f7e46d87de90ff23e443f47eb919e1faa465c8db1195419647388608f8f1f1c441482791da209a44ac8af11291f163e28892a0c7219c45388128fef18e43fb50618d9e417e43088e7117d41761148108a0b720f447188eea0b30be41ae505781621bb4828505591ee23a21b2c44b06c9414e13f828108ad414617c8330a0671e4c819503788e640da3fac8ed0fe9413e820848ca09b0a3c235832a907723b441d504b8922124c30e504986f20e9a823c55d0b7941161be904385f211ac22b504191d6216281fcacb14ca2dbc81ec46d030e407a81dc0ff13e140e611f823b08da067281bc37907c140d620e821aa06718cc3cf5031831e0872817c69b095d40b6405810f91ca205a086c10d002e043a42dc903091a1f2e3e5885a91671ec44598660a04f409c3d5502b91a223fa814c08b0382086a813c8ff105f2344417482b91f220aa812c157004d408e2b185a491d723b447547f991f21fe2810c901100322bc40048f791f223da3fbc22501ce11bc11f47c98f921fda11ec225031208f280fc2250479407637584510c39) (ReplayFast.packedGroup 6 0x7440ab917d9e9200b48bac1ed010145b601888c5114e1f548b4c13300fd442e3eb910b0d99459688587d6a24306ec267886b11ca1f342d54f9f841a21c263ec7d506e2229c41b45918b221872470c06522410ac631a85a483773e7c470805503763b6c036806f00d63d8c7c28f2304ee1adc63e8f8f0f1a1ddc3c18f9d1f4e3e942d883db0e561d6446e88cf103a0ac419d8f8898fb06ec76d91651f3a31f47c4516591c206ec76d806f1f0a01b47b183d10d6e01547cf87750f023e9c7d285bb0e561d6446e88cf103a2a620ddc8e100aa003400e81bb1f3e13342618f9d1f2a1e343ba87810d221f9c2578f8f1f4e3e947a483c30be217ac0f9839f22ca2a4c7c285bb00ea3d8a63ec8e100de3e140368c7d1ec545960f9839f22c5232647388c891c33e7c3c491651f3e06ec7ce84bf1f2a133476d80451f1e3e2447086bd0d761b647c28fa7013601a41e9808503ae2112470c1bb1f3a12fc7ca8f9f099a3b6c7c78dff20de3e1403486b722d23e9c2d783d3010a208442a88e1230945a63b78f9ea0df123c3488045095e12b431a827d05ae0b1c04d809920de1dec2d2871f0c26159c29480d1004d45963c38f9ea2c70f4c20880848fcb23943f25155862e1a0c282919aa29320c41b8513782220cdc1b850ed8d6e09dc8b882ad07920cdc0e590c7803e0442851c277234531f603483d103d62a64422c81711ca21148bb48d7841e21c6020809a8fcf1a443f3473f90421cfc42a88d6909701a48c541b5801206d23f8c48b06e51f9e2cc90c68ed323e442584368dbf1b7c33a46b583ca1f9a0fbd18721923e520ddcf9f03ee1e240dd468f84ee45922d5c133010506ee02a8f8f0d1e01b4037806b1ec63e1479183d10d6e1ad42d58f9d03d606ea2d5cf851f1e3d8c1e887750b551ad60378f850d6e3e3c0368f6307a201ac791805503ae31f47ce81bb8b6212ec43888cf0fe2090c0dd468f9f1e015476d868f0d6a3e740ff87691f0a2ab47b180711e46047435b8edb00aa020c3eb87d510aa229c43a881f097645c42d683c9039d2ab62d891368ed33e3c76d86b500ea01cc7b18f23023a3e7476d90ed22c51ad63b4807500e23e1435a8f228ed33e3c02a8f630eea1e047d38fa50d6616ec1ea91350e5645f2347cedb1f1e1a3c03a80711f0a3c8c55686b5823a45b2347cf631db63e3c347821b03ae3e3c02a91690d6a3e1404090e115311ad6039918e8d1f3d8c0eb801d21463e7434786b51f4a1da47d390ed87aa43b235ac5b10d6a179c44c88cf0fa6020a347c6910d1e3e548ba8fa4a14701547b181d722d2428c03e51378d6e455454c50a38fae215443a91350eea3e9a54cc3d122e126d61078041012d07de0fb81131f12048c0968f2321e23be246fc76307f91efe100809a8b570ff40f18a9883ef452476d8f9f03ee0b7c3c687770f063e747d38fa50b5e1cac2d58f63040e429c7c2806922c221b44738861013600a402285cd1f2916ae3598067226a21cc45388df0eb20f241ed8f8504fa428a2d3c5a70c0616aa0fbd137136a3e3c3df81f71f0a3e3c4da87bf155b46447ce42c980d246720fbcf9d04fa0b5c35e82c901360fd402280411f4e3e547a485af0afe07dc5568aaf0ac6168c30085c48f7f1dd43c08fa71f4a1cac3df86e101351efe014804500823e547a48687073e161425187bf0e7d26d67c782091f3a26d47c29191a2c61adc03485af07a646448b049b584123e7413e82d70d7a0b2416383c907ea06f40e28fa70d6616bc8c884bb00c63c8c51f89b5011a46de0818026a32321cc45388df230b1d643959184a26f3d8c0338f8f226e075c0f581dd1f3a3d243ba80411f4e026c16b91931f0944de7b18f8f236e3e141e8919115320ff43ba8763226e3e728c8cf8f07a21adc0338c7d1f3a16c48c884baa36f3d8c13e82d70d7a0b248db809b00822a443c08f9d236a44da548cf491f1e3e941e1839f152146de35e82d704fa0b247b18c7d236a3d8c63e8f9d0b623e3c7c4848b194146d63b185caa0df123c34884ad095e05fc01382ff01a2040c8374c7d9f1e1dd43c085ef041e3e9c7d283c31e9216ec1cf8c7ca36707c47a4515983e23e7288fc1e51f3921be00584bb22b21f023f3c0630b62090c25d911f10de002446d87e7020146c624784aea35f07bc7a451ad83fa3e728aad1550975462e8b880850792462c7d351ab8c6e08ea8d4c6130c1a17128d3cf8f1f1246962458a9ea3470ab41b988319062205a8c4c43d06b51fb647287eca29346248a451a187a20aba8cfc52109614636247918c8cb7196c32c85bb226a0f548bec87322fa1d628c3c5990b36461c7ca519da2c24554042c2770109466e37186f2a333029c089810aa32f159c30e5195866e042a8c9c3db226a46468b89155a2aa21ca8c7c11d1e45463602585210959462e2e181d0a31304cc7c451878d0e3e928c2c77b1f49460e02e9160a2eb07a402c9174a1db07a435990eca3032154470517f91ce22d4330517d914e237a433c27d05911efe3df8866a2eb00c42e690db00f943b602e85b1097621ac43888e5119e1f343f8807d000606e235ac57122e9021635a90ec8107020c000808487db0fb4164517b8062128a8bcc203212545de2458412a18f123c86351758afa16047ca90c71e9145ce1808456a1b7436c43051499f3e1e1c8a4517184ee)) (q (ReplayFast.packedGroup 6 0x1b048d08fa6906b3e740ab883510e6229c46288938376132c35490af222a468c8a887bb1f2a19dc7d28fa11f46123c2cf86e521361d0c87248358faa01bc0dd84cb0d5212ec8b085ad1f4e17a61fa81d08597059c44c81bb0d5217a42608f95091e166485587d522863e94864866b0cc61a5c1658f85041e1fc47b181f72276463a3f8c04100da380404b42cb83ee1f541078041037601bc04d809705a6044c7c78f890d9622f446088e511b6236441a8e011ec61fc419b82cb079245044494e0182ae17d401380df0c7229de27785288bd317a47c2884b11331e2c7c7484b83ee1f5410781bb0d521b3c45e88e5102e463c7b1806d02ae212a2f4c1f70faa06ec354806f11320b4c1f685e91f4e454c7b148999f1e22647b181f703761aa436788bd11ca21ac89a889291331f540378f8903ee06ec35488990d9d07de3ea81bb0cee19f40fb48998376055c3ea820f0d5222f446188e5119e21ac42484bb0b5a07441e491768bcf08b406341679132059c7a485e70ee63e9a2f3c5e7037506e639585bb07b606e2463c277067a435244ccf9d0f16059a44bc045225d179e26585af22c221ac47288970bce16043d9c77f1f4917a63ea821303761aa41f581cf0b5a12ec43988a7118a1e148c842c98cf61b220b3c1670f663e140dd8f8f1f3a132c7a485e905923e941e1839f17b50b260dd8f9d09960b243f9c7671f4d17a63f987d503763e3c7ce84cb05923e9c7a480930ece3e941e191a3073e16044618a25119e212444c841504da17a23d9c16703763e742658f490d521f544638f630b621ecc25d48c782ce1f5403781bb1f3a132c35488c705ea3e9c8b08873114e231436848c78faa06ec3548f491f3a132c7c788b51f2a1fcc0498f89091646ec53b8fa70d860fd48c588bd11862394467886b109212ec20a85ad073e231c7d24a778376132c2d7916110e621ac45388e5118a225c8448eda8fe706ec7ce84cb1f1e1fcc7c282c91f4e38043b38f8f1e923e941e1839f14ed38060dd87f30d8e0b8a6fec6e50ce91fce0dd84cb0d521fcc548cf630b6212ec43988a7118a462a3f9cf490fe63e9c0dd84cb0d520fd48c588bd11ca21ac8b548c78e5e1d9245ac03b215e417c39847f38376132c3ea85af22c21ece43588e5112e179c2b885810afe3e947ca869b2191059e7c78f4903761f540b384c11f2a450c7d2839f03763e3c35487d50376450c7d2867b1f12122c3d941b983721d648c087f28ea33d247c787d5037613047ca91431f4a0e7c1e1875091271dc47d347b3a1221b2a3a8cf891f1e122c54745b7807622fc45e88e711ca218443584a1094612ec2c185790c8a139c2ff88930b790f3e86986ce82cf3d243ea88c71ec608245488f9502ce3e3a1ccc00f02150bd613e83f520ed059e01d81bb0cfa1aa47008dfd1f1246fc7d386cf117e22f446188e711ca233c45a88610f6621ac42484a1094612ec31484e70af216dc2ff88a3115e21442458413082a0f341e787510732059c21b827900160bd43304a918faa450c54848c79f1e3d243ea88c71f0a01bc8de91c4a38f1aa41ea85bb0f62104a8e2cf8f1f12470e2458beca37b46f48d348c78376464c89188c71f4d46fe01d81bb0cfa1aa48df51c18f6a21b28dfc6cd117e239c43084a30b0a231a8dec7d501263e3c7c4848b237643c47918123048627c28ddcef9025a28ba1f6c27d07d9223e476888e8e6319f48a2456f8e6218740ad856e8b2716742c951a183761b3c8a8867b1f423e948a386e50f763e8a8cfc5850945467613b82aea31f09dc35591a09db7012c76d5121822a01fa87ec07504fa0fd487e47d58faa3e2276dc48f03761aa488a91510cee467c7d048c78ed63e923eacedb0faa231c2d69120a3171b440dd51218376138c354805d097607ec8905101805a07d404048c783763b6c3ea84e30d8e1aa402e9101231e0b945fe85af1f4e462c7a4802d03ea02043eb8855118d462e0dd84e317fa16bc7d385b11ec60fbc8c581cea31f01740dd86a909c6463c7a4802d03ea020489087d722c221547d388c7918e46728c7c1bb09c6462c89c8f6300ea0fac849518b80ba06ec35484e303ae080c8908f63230f16c425d51019db601740dd86a90faa1b1c2718f8f05d607fc5fe85b11ec644047a4802d2375440676d81bb0faa138c4ba897702ae04cc504814b029a01c402391008c1709dc30548939126238c44f51858d561a3a8bec67d22db1a9436647d59f3a3b6c0dd84cf00ba462c3c28fa52346231445387d522fa01743bc8fa70376133c3c28fa5234622f4472886b226a3d8c35484bb0b5a231445387d5231e205c0ab918722da3e54027819d083646140e88f8500e21a3c79151bb81021f5c42a88c70da1462e76d8f8f03f2462a8c3c05d0376133c2cc91871f2a45b488a51b9825601fa8c5cf9d1db6462c7c791b91ec646ec0dd84cf14f546ee0dd8edb099e1aa48c581d7231e08143eb8f4910aa00b409988c7226628248a886770cfa05347d0918d1f2946e602e81bb099e079c89091351f4e1dac7d2867b222a231445387d50b55468e33d911487db1b0c1f6519d8eda4646366867b1f49463e0eb81bb099e16aa8c5cedb03761b1c17282eb0ef21e1420f84291f4e3e94353867b0d9622f446288e5114e21ac3ea918583761a9c267805d097644d42d68f6300ea) (ReplayFast.packedGroup 6 0x231a46dc6ab0da1236602d916291a3133489c48cf80d22ab245dc467223122e63cc901c8377123c0dd45e980ea17a245bc21122ad22d626591a2915f015c8c248ad80b61a3a453c48f228d22960349192914701a454c48a184ea4292288c7930a2103ce2a280f28f471e4c3d1428784ea0a1a146c27505190a1613a8284851709d41454233844208ca42ec405206d091e1118246855709dc15542ad84ee0ab23d3c7950f4d1eb63ca87ac8f531e543d447a58f2a1e923cfc7930f3d1e863c987a08f571e543d541f789ae07da401c85d1005213e457884e90fb22bc4564855915e21f217bc85505ed1f0642a87c08faf21543eb47bd914e1ef2439c8a710e51f8e45387e2814b2344052487b91a221ea41ec8e310792136476884c8f7323b43dc487791da21da428c8f910a120fe47c883e9047233c411489f919e2372443c8db110d202646d88088fbb239c3ee47af91ca1eba330c8bb0cc1227645c8660913722dc33045ff914a17fa445c89f0bfd222645085fe90a3226c2ff484f914617fa426c89d0bfd15864458560904722242b0443790a210da3ecc84f086d1ee6426843685ef208c17b40a58fb20292005c7b900151ede3db800a8f5f1ebc00547bd8f7a002a3e0c7c10015226611291aa878f084c1e3486b80d245c2430c4cd2305212613d9112902f1e5c87942898d0a0a223f9c48f21550576113815c8e671e5c399430384fe0c0a163c27d058d0b1613e82c489e312442784239844a08e211dc225047509061128240854f09ec15342a584f60a92150c27b05410a8e13d82a2858709f416144ab891e12aa258c48f09611bae3cc86ea87130a041c4429f84f60a7a3eac469206512b624784ac8953123c25442f580ea0bd23d8c075214d1d4624790848973018c0348f1a8377146c2564167889611141fc4001800212e40b380631e461f5440b806d1bfe06ec856809b027601140208ef91f2a3d2411684c115c629ec8d5823917f611b40b68bda80031f540b380691f0a0b4c25c881700da1fcc0478751000241cc3ea816700d23e141698f8f09723d240f791a680031f540b380691f0a0b4c3f9808f0ea23e247c780631e46122c00085ad102e12e40dd86a900da37fc70183c907ea071c1598fa7234e04443d881fd03de02b42078f9d1e9216fc1c5859503391d460b387d5097201a47c2827d102e01b40dd84cb09823e747ca8751091e166425590c90d2e38023f9c7d502ce01a47c282d31f1e3e2425c881700da06ec04b8045007e3e54260848b2375000625c8817039e059c3ea8899011e01a47c28f8905a63e3c40b84b9091600040dd83c910d63e743f988b5234e44540f788bf11863d2447388cf02ae2184424916f11b122d625b81669133059c0348f850faa205c25c80631e4601b404b800f0022042c15981d08ea33d2425c8f8f03de1d42449c5630b8921ae40b816700d23e141fa8fa707d63e3c25c81bb099616bc0fe8aae89731f540dd816700d23e1440b82011e9208247ce86a9099622d47ca8045091e09f40318f2300da21ac04984b9037e07140138103058521ae4358f88897312e45fe486b8faa205c1038f8f091606ec1048f9d0996059c0318f2300da43c48dd433589ae22d2157c6ab04ee0f3c157432f865e10f419a482182be086240bcf6300ce059a398c6ab0d9914862ff84371042228a28fc4d70e6112be09190b483ef00ec398416782ce12bc7ce91b30faa205c7b181bb02ce075c6ff804102ae07dc33b867b0cf219f47d28fa11f2a167c24781990962147c290903883ef205c7b181570faa01b40dd84af1f3a132c0fb816703ae212e3548893212a445240bc4af1f3a07940b344af9f1212bc3bc8fa70faa06ec3f981f704ee059c0eb86a90d9622f44728817227a0ab47b1833b00da43b479148358d2e46323f8c487208912be0b381bb1f1e20d42608f95235e1f54022848f1f1e075c2cc84af095619ac34b87f1152120d60fb8f8f02ce212c8d741f782ce075c0dd87d51f0a09f403781f7099613047ce8f95008a026c1698f8f235e1f540eb8045012e123c2cc84af09561a5c7008a90904322bc42841f79f0a059c4108f4910d607dc3ea806f03ae447c41a8f6283ef226443988a7118a06ec35481f70d9121ae0b38f8f235a21ac7c74edb860a0312435cf4903ee1f54037816703ae06ec3549115117a239443584bb0b5a3e8c76d8fa69f4706ec35481f7222a22f4472886b097616b43ea806f02ce075c89a910d1ec53b6e2f48a9183c63d8a2f4c1570bd12366207838b033920867c2816703761aa4410889910e6229c462915903761fcc36448998faa196c7d3816703ae06ec35484bb226a16b47b183eb039d20860b381ef1f1d1fce3ea81bb0cf619f47d291431f29196e03782d307d90b2e42a882082cf1f540b3865b05963e741008f630b6206ec26586a9097621cc45388c5041a3e3c7c481bb0996122c8d191c70fe63e9232dc1bb05963e7426586a915220b2c7ce81bb0996196c3ea81670d5201b40ab889311ca22f4368489384ee205c43582af0f6712ec1e485ad03a1196e3ea8f8500de06ec1658f9d09961aa432d82d307da3e9c8b08873114e231436481bb0cf61eca41ac3eb20e5196e1658f9d02ce3e3c41a8f6303761aa426585b1097621cc45388c504fa224c3dd90af222a00947d18f950cb6))) (q (q (ReplayFast.packedGroup 6 0x1ac0588fdf0132011402190011f5e0cbc18984bf025a2852843c12d1fbd421684388a0a0f31af434989d390ce0b1c15287f10545122634f82a480173f7c08c90130016172c04e8f83139e12242d889d2891307ac2ee8ff113ee107c0d48488939f28fc4e781ab13e1244616f8ff080173f7c08c8f8300163d841068ff10916090c4f74821888a0cc23dbd0fb0f4d002e0eb8fdf023202847c1805f02a200cc410822d00163ebc13a83130b0303143ef87b680173e0c0a89013013e406c2c085cb02e616c4488800aa0ef1a7c151506f80da081c04a5067a3823c82825c1bb1e253e167c2918f00da3e0a822c6ab0cfe40ba81cc7e7200140de29a8f46a06714d4806502fa162407684088bf0d953e16022809703ae450c4da82091f093e9e3f588109f23011404c4be988060ff41e88be89f0f166c0ce4f859f063d84891901a9ec7061c2368639203d3d2633f86ce9e5b2abc7894a938d562a4a1f0c7cf0f9a4204087828b21760ab48ce846107260bbc23d87b910820f82296c05b2201149e29386050a590dce0878f2b10d6007c1b94d71807635c2795c6b700d23ca6087919505593c9e1ab86c120e93c961ab8a988b2b07ac20945918b2a1642557c67d155d3c8603391869e3f0c8441487d89adb16c46b64f1d82ae426a78dc37d07793c6636182c69e2b0c0433a4ef782ba009a701c59f0961380634180a1006e0c5c0649067094135c62bf849e9adb07ac4e94aafa0c228aa556c065231d0ede1db85a0952738047ca45b9a17a22f488a44b9918a1b421c7d065117e42ba1b9c3c903a1028e1b980a3071e12e40378e031e3216e41698aac945700dc7a444b9871e028c1b98a2b1c0635b478c84b91ae22a4c5574d718b761ddc7964d6d85be3c64556cf1f1e3a078c8d24a9383ca1e347924a7b8d0e128a515c38f01460dcc7018f1911ce380c78d82e306e63c641c780a3114a3cb453d81e514552a460d684ba94f73c644528f2d155e16c4515c7791e49272e2cc91b091cf29ec5fe81ab166d21961358b98871f380c1c780011f0e1e34701800101460e3c1b98f191f0e3e143f38f1522863cac78f83c303ba0e7c2598a928b73026c01f90de8b07011434884ac8a5f122c8514489939606ac515438f9e520002051c0a3071e084c7018489012612e678f91c31e3912261c782131c063c7c05180011e3a239c7b1438f9c060dcc78c8f250b62028c0008655199509be8a586d0814700040518a910f0e2ab2051c0a3007e00047018f870d22131425c91b0848b0b5c0378098824b17c48d8411b84fa1b04433802707060572051c1d706e6000408d8f91041e084c092901d1c0635c46b68ef71e423c6478a8f1f01463c9c3c08f2b07860e7c2c285f118f505c631c823a8147019c11681510a0200dc7d38f490b6616e443188650fbe20243f580c7019605cc0b8852f014611842c1838f0bfe214c244824504dd407629a8f849f23046c701800115223e427d3c0370d523d248ad84ba8237011408d8e031dee3e9c107821322863c5478f8f2b078608b41cf8afd113208ec31c84aa9f4f380c08d8f919e4a0dcc78c85b1000204940a48a3e8da712b4255869b0b491b4636986590da13d960a8803301421ed2364c8bd0d91380e29a80008dcf167c817411b808a000470186912362046c26284b98be23c9208dc0451c061a448d885f11eca01bc00d80451c061a448d884ad0c6a123c0008fa70236407435c87130a52184c37386750e82169410684b91f21407677c80009f4f131477d4f659c06011434891b10be201147d38373012600047b28125048600042a489f89f2313147c84f65898a3d927d3c14901313e9627780ae9f4346747c4c7bd103d3c8e28084a086e701b41b98011039a3e241b9803f1e4600027c4c06d06e601140088001152208240e64f85897a3c82791c209011a3c8a700d0d31f1d0dce036800106e638047c282df1f1138060368373000238047c2cfa101353806036800106e638047d08f8505a63e227c2c00105c614d43c58f849f473e3c33e803b20f13e160008f251f4607c48868f849f470004792865515613e861038f898a6a3c7a700c37300023e24000878b1c013e5603091849f271aac1564f8f8cfa1b327c4c4c71f253e1e2638f269e9314048594aad898e12f47cc47578d2e12b227ec14f0f690dce0368373225e13f400085351e4a17a632a8bfe89fb026408980011c022a442478691095a052406884b904fa1af4013822720dd12e625c84c51f163c945568f8686e701b40008f4905ae3e247c78f9511ce17cc2b885351ae235b478e8f2709161aa454f86d103de22fc46088c31e2a419446990d7211e055c2f485990b360dcc1ba81d11e5a3c8479582ef07921cac33e849d0eae103c39e84fd0a22120c230839121893e5629a8f951e493e7606680269f2b19540fe8ab09f1f239c04985351ec63c727c4cf4905ae380e70180009f0b14d478a4f63891628ba7a4c4030dc20b8a794c4c50a6a3c92791c1250a6a3c9432a8a40824b04940978ef69df314d42998f289c07131c29a8f269c0313142638fa89bff21d416582ac955b1adc245833b21452a6636082c69523131425e8f9691f319f488a400b8fd6002a476caa714da093452b48e7824a04e478e456fa09615ba472c0612255238e02d912491bb133c89948c78d56) (ReplayFast.packedGroup 6 0x5720b9c13f1e8e025624585b8801702547d7800b20263f7c19c901709960cfc0b9809305b23fc40fe91a4867f002c0dac13b028240cc7a34173836a02547d780431e260cfc152846b02e50cfe8098339202e132c35480951f5e010c34f869d2002406c3c780370b9a217c85e8f2104e63e0a0b9c1b520a20cc478990130672405c26586a9012a3ebc021800b02263f7c14e840d1f860cfc4bb8f4700d604fc877900d1e5a05cc800440d888a112c03782c301360b1c20c83fb0ce206f4877433f86762f4219cc0951f5e002c8098339097e1314800900d0aae1d4219cc0951f5e0b740218693054a002c7ef83391e8e01ac09d809b067e470c7f8433f9e2606d423580951f5e404c1d982071ec208e47c185cb045a16c458c43399d923b3404a8faf04623f0c0da82dd00861a4c152846b00163f7c19d8535201a05048288bd084e701b4103809a84630b74021806f20f108be34982a2836b02547d7800b20263f7c0da809305b20b747f8901703fa122c2658a9e836b02547d78043053e0a8c349869d036a026c213878e836b02547d78693202e1aa4809869f200212fc00581131fbe01bc036806b1f863e0c7a3833b0d6905ce368814f0caa22fc45e88c10fd242f44438f210aaa3e0c279815709623d842b881f1045a00cc0b94095a026002c04a813f201a04ec141832f1fbe3c4c18984c50caa30d204acf47001640dc80681411e2602847ef8313006a02540da8f8300da0114089901300c608bc80b858309e603243ed87e3021e204c85d82850cb2412c3479087013508be33f88a1099607ae84088bf222906d67a390331e8e0a0c00590131fbe0504789832f062607941218a5b01262cba02fc0a1062600d402f827502a208b42c0415380be1f943f681b5020102568009013097e400480981531ec215fc0058095012600f47ef909106263c4c0a085e92019054e04a820d02a5025604a8f83202607ac80681e504e507ae04a8f8320020a0c00590131fbe0504789832f062607943d98a8482a702547c19001007a1a2c13a800b0226404c7ef8ec71d963fc40f5840d201a04fc0a08f471e26017c05082430626122c85d880b101e1f943d787df101204040aa8153018a032413884e7067e0ce4118822f0ca61482206c0951f06404c7f881eb2002002c7ef84d104e6024c8e14273a002404c26880951f06002c139813b1e8e090c53242738a8240041418fdf1e260cbc29383130a022a1a04ad0010016044c8098fdf00da02544088f13027605047a3900d09a219544888ff1091607f45128807108e09cc1158a731ec208042064a73807a1a2c8a2839b10d21f0c145440da23641cc1c583c90819289601e868b20ca42048a284a305163d842b8838b20964422488c2072002404c80684d100da24447e182d3013524467ef8a93202e0b7c04d4273891607f413948119fbe025401e868b0016044c80983132176203c40987df21061ecc8a284a309423d842b88501040217d4806822b027e03140508f468f6712fc80940958506002c8098fdf008200fc047808d1ec23c4c197831303e229ca005d0131fbe428c7d7800b00520114020803f20023d8478984bf0afe0c4c848400ba026002c85190a7202e3ebc0368fdf012a131425f8097201a4004100869123623d840dd8f13065e2264189812d048b08b44ed4095a026002c85190a7202e3ebc0368fdf012a196433b868b0d12400480d90ad0dce025c12291b11ec2075c7e18571007201a43d982851016204408787eb0d1e05e47a3822d1e56029c78947b386263c4c0dd900d0a6a43c47a34095a14e405c7d7806d1bfe28943d9900102ae00f47b0914510d21f0c145904b0736244404a4dff9f5e3f7c1c590b903ae08041038f611fe200e42458dff05151ece03690b5103221b45129001007a42cc43487c30516412c04a82d71f8601a435b87b310d5412e1008207215528967ef8691215a289409c812d2096403285ac06d20ca42048599001215a025c145820100723d82859c03d094615c42bf8f6104020672856c06d1f22025c16f820121573fc41cd8f60a14f3ebc03686a9099619fc85390ab1fe21b3c45f9081216242b2853cfdf00520114020803f20023d84789857f0626429a855c2072171428e0059013008642ac80b90a31fe20b6483750a3808601b485190ad9ec2080404b50a380861aa42658fdf02be0cd4800869f2362122c851900d03763c4c44c822d025a2782855c043001601b416e8098a14f135c84850a389ba04e45175089873642c46ffd099082916e6030833b0d56428a2cac325053d0b2e28d900c80173e0c2ca8f4700be002c789803f202616c41658fc300de091404c9017059e1aa42658faf097619fc2dc42cb8b62017c01f8fdf06761adc6ff9017211221d4165868ea11316c425d9089097e429680690010d2206ea6ffc6b7099637fc25d45958016165478950898b62131425d508785ae3f0a2cac06b21e1002e7c190131fbe002c7a39089210e0b6416782dd1fe23f0c80b8065231e0f4440e908f09161652843d087211201ac0588fdf1f5e0cbc01a8313142a12fc8008045012e42942148ff0a14b075c0228faf1fbe4294373901b09160e7420a9099050942962018faf1ec205441cd8a11050a0f0c408869b0fd646c42b88176a12b010c19750918d1642ec83184a2a113)) (q (ReplayFast.packedGroup 6 0x1bac80b86a500163bd402e88b7097614ec29c88c101623b1c76590870dce400433e9061206f19f481b5087a032002c77a805d0dd6405c35288b70a7614e425d88c1203619ec843901303f62372843c6eb202e406c33d900d01623b1c7659087117e419481b90010a36428e2cc87f2a10f1bac80b901b0cf645b480c48b7918240340058ef500ba406437590170d4a21d443987d7118a421c04081f903c207b40fd8ff11f063d848098157116e0b2480d508780163bd483cc02f00623ebc8008f2d8d3e239a58cc59f202622d480d46eb80163bd47ef81330dd51f4e34888e68dd72c647ef901900163bd47668ec900ba1f4c1cc84cd09863c4c809900100561f9c7b090790f9e1f34840810f0c163f0c0398f2d1f5e0c4c11882850d120e6c37550798fce3d840058ef51e2600ac825c1ed00f51f4e80c86af00163bd402e8fdf0fa64004348904b1f860cf429982ad201a207c89888e700fe00ac789504b8fa6400480c800b1dea017458c8ecd1d9201cc796904b0a664032796c0511e59412e34888e71e263f7c0058ef51f5e00bc03f87cf21020cbc1898231050a2f1434482d520363fc41cd8f612073013c37348e7809606ea3e9d0190d5e002c77a805d16323f7c7638ecb006201fc29c853b0a661f3c3e687d320ca420408790bd211e182c25d8fc311ce3ebc3458231206f128c25086290aba14347d3c87b1111239e039800b1dea017425d85ad1d9a3b2479682d1009a3e9c7c18f212026239c3c682149f4f1af403982d110ce0f247668ec91e5a01347b0800b1dea1ec47f881f322ed3e16344823089bf002c77a84df09aa40e48094f2d85a241e2305c6b10c152c6658c8f469e53130c8004f2380163bd4014802f005a3ebc7b08dff85b61a4c5f3c3b305492a4e1ce8a92963314f480c4a938d120a2a542c68b1e451bae80d87831fe113b627686ea94e70df41fd4a2590be21a479587d7022601fa0bbcfa702ed0e660058ef50732130c025900092ef002c0fc8ef492230aa47f88f8307fa0f445f3488b8d12222a461c07f21c20ab2460c5332031222e3c1901a908f467c80d481180ea41e2403c1f50fdb1e34809459580163bd40f381db1fe20ecc7b0439980163bd426484c3214907ae00581e11de905ce29e8f4680730ec42ca400b873200fc00581731fe2084c01c86a90d6e405c7e182df036b01bc04d40398732002c0b98ff10072405c0da83c680730e6401f800b02e63fc41098fdf03d61fb400b806f00d63f0c7a38f951032043c84088bd0f6640340a0809d05b23ebc40384c12002146c25580ed0b320c147b080391141201e7ef81eb0fda01bc7e1806b1e8e0f3c7ca47ed873200fc00581731fe2084c0da809689d304ec88243998fda05cc7f882d31f863f7c2748f8300ca0b7c80b86ab05b23ebc789803506262284405810f0d1e3d1c03582ad066e420445f81eb0016084c3d9900d027e0e6404b47ed89d23e0c789800b02e63fc41098fdf0fda403404e8113027e3d1c0508243100e01bc7e188098d6e2392403c7ed201a002c0b98ff10426027409f8f47022613a47c18f131fbe3e7c04d8f610086017c7d747ed801605cc7f88213100e026c7898fdf008a010c8008faf065e0c4c3f6480780d640da274cf13001613a444b9001006e01b40b98ff104263f7c7cf809d225e3d8408980431f5e0cbc189868b0462203c3ef87ed201a04fc7a380a1045a03123f6c5410a02149c5e344e982e63fc47ef82d905be0b4c7d790171f8619fc35582311016420408788bf1f2a3d1c274900d0f67131c36644e9827e13a235ac209217116fe83084a0846300d418990ba82e705cc11890168a2f1e0480d44e980d201b400582091fbe025c0078029008600fc7d78f13062642ec157cf29101507ae005867d0cf640048a1901a82e707ac7e186ab001601a427490012286406c33d82af098e40340b9913b1f0905ce7ef811302e50abe00584e92002450c80d867b03d63f0c03486ab1fbe1b3c15788bd07a2043c7c18f95055a0824036884b1e8e0cdc86344e983d63f0c03486ab001617447638ecb0cfa130488a82af07a23e0c2db820900da212c0ab8f6083d708c480b81eb001617447638ecb0b7e0b3c7d782750cfe145c1ce839b20363d848a18041041e166c800819d007a053c0ab8f830d5213040339115117e22f483287b5217a128425184e9097618a42ae86450b16194e448888a8a2f08c480b85bf059e3ebc33f86530a2e3d82329c5bf059e3ebc11890170cfe42c484088bf0d521b2a2dfc1eb00de002c46b8f610b7e0e7c1cd901b1f5e010c34e82a48b7f3f7c0f5848b17b108c63c3800a83d7002c11881eb0f02405a0f5c00b0462450c800838b00de19f40f58faf00860b3c26091151186423c04d8fdf03ae122c20a41eb8cfa07aa118c38b0806406c1188faf07861a2428bc06f00163ebc7ef865305ae405c4da820f00823b3476481eb2002166425586b5098e40340a0813f0a26145c789832f1e8e17cc2df83131f06078c1218a5a8d6b445445f9081051600d40da8f1283d700f426081eb0515194e46b800a8463406c1c5806f00163f7c7668ec900860b3c11890170cf61aa404d81d70be2122c20a908f11861b3c26090010d3e43222f4c37d090e0fea2c0c37121b21b42290c6010b9110362359050867f03842934339837e) (q (ReplayFast.packedGroup 6 0x242ce488983d605cc01c811d1f861adc090800b1dea016c1a388891ec200b404088e30f9a0cdc08790bd10d612ec1e485ad2056044401c4889824200e40058ef50712055c80d867b11ba1b9e018802b20023c4c053908c83d7002c77a81eb0b2b07e47f841eb80163bd40f583b303da3d820f5c1d703d63e0c2ca8677a06e3d822cac12100163bd40b98039023a3f0c02d804d02ae0a9433b884a8243002c77a803900e23e0c0f0803900e2002c77a8121202e133c1a38173023a3f0c2ca900d0dce002c77a8121202e00341528677104b1a7c800880780622372373c00b1dea133c35b805b07660ed47b0901b005a19ec0409131118a1eca2cac00b1dea00e40909017099e05cc08e8fc30d6e01c47c1805b0a26207c435859501061f3485e84bb03662cda2ced06500b609dc018867d0f6a128c25084eb0c5214fc3e388888b2b05cc01c811d1f861adc0058ef500b6048480b84cf0a26207c156833702260432289c00b1dea44c40408031005640047968f12868f05cc01c811d12223f0a090c173007204747e180711f06003434982a5071616540908ff10597228c1e8841082430034349803900e23e0c1528595007201c43c6842712d504760398f24818f1aac8574039823a002c77a8f4700ae031c8008031216601fc3e6810f00723f0c35b90b4823b002c77a8f29018f201c01c8fc300163bd47a380571d8e3b2c0638f13023a404c3f38599202e04847d7802f068e429c03f84e105961fca1a3c67f005e1aac02b87cf0f9a420408788a1051622bc7c9919d06f211841a1834709bf1da4412831e8243201c027811d20261a7c4e5411d818e3c4c4038f4700163bd408e90170fa6403409084df0a2504760058ef51e8e138c08e85138a26002c77a81fb0105144e01c8fc300163bd47a387cd021e144c80b88af1fbd144e0638f131e8e1f4c81940c7900e013c01c8fc31e8e002c77a8513202e1aac373901b0cf6031c80984e31181031e2899017100e013c373901b0cf600e47e186ab00163bd47a38115014216648d884ab0d3e13cc7d780c710321672063c00b1dea00ac3ee9081018e2a4c145822b1fe20e2c108819a8b3b22b47ef4513900e1a440b980b1009e46c4256859d21a61a44403804f095a3d1c2899032a1a71c6c29450c5805a13648a250b980920a8a85ac68f1fbd42b61cd8284900f201c8068f6102e61c6c85648079ec2002c77a88071fe207cc0168f4700ae048403d87cd021e3f7c01c8fc31e8e05cc7ca8302900f3d8440390ada02e42b47ef50b3a14e3d1a852c69f214942b601c8fc300163bd40168f4700ae047c7ca881f2262133c03f50ab8e364032403c8071fbd429e005811d1de9201e0058ef5100e3d1c01c8fc300163bd408f802d00ae01ec3e6810f0d6e1a3a83cc689074201ec406828a94ff01346ff496b9f06404c2e585b114fd22de00682a482a7090c0a94847a0ca002c77a802b0cbe1f7415082a5060a014406290010cfa128c0b7816512d61ed232fc6770d3e1a744239000896301d41f588668713013434e83bb05490d5602584aa8073002c77a8f471fbe047c02b803906aa0e24267853b1f5e0b347f884b100163bd402b853b1f5e014434f91b100163bd42cb859920363d8433d802d03e62372258d0130972002c77a807f010600bc0ff88b71f5d0f9e33f823087cb1a7c02884b08713002c77a900109b600c433243558dc2405a01ccf471fbe05cc01c83038e32405a01cc00b1dea047c02b803906aa0c0c29d8fae860705cc0058ef506060124028804d1e2640047b084db03e6020c3e790650e3a28ac806430382e61b04163833700163bd40fc800b06063bd21aac00b1dea01d47c184cf03ce12e40414303899e1aa404187d12262435c46283710d9a0c1433b82a28073002c77a811f02e61b0402b8ecd1d923fc418182c510ce0d541a98019001a14ec7d7803908ae0eb41c4866705490c0e7f8800b1dea047c0b980571d9a3b241f583e707ca3e0c181835308ae41e401490a71f5e0124028804d1e2640047b080a109b619f40a8807f0f9e44c43da88c50cbe1b32853c00b0a763bd283ccff100163bd408f80388ccb12e403f403980163bd402b853b1f5e00e41d88f13053e0c14332453b8d52133c29d430387ca0f9c0b986c100163bd402b82c7002e003426786a906063ebc29dc02f0cfe421a181cecd1d920c0c18286651e2600e429d46658d52002c77a84cf0056028437587cf22621f7446280c91f1e1b3427990010cee12b2181c29f05460ec4332830308ad40660188080897344c425c48c1a2161bae0158057224105ce375800b1dea017483c800b1dea05cc789802b025201fa375d07920321bac4609016a14b01448d85087a21601fa83cc00b1dea1bac267901682e71bac80b800b1dea133c0b9417782ee0a2a830c135201940de00581ed1de9230689888c50f7522de1668ff08b6f04cc7ef453b8646115a0b9d01902e614f42998f47027a40320b9c00b1dea017480c86eb202e1a947638ecb02e600a4025804720023d8433e86cd1f4623142bf91310b6e076c0404173a03205cc0058ef51182403483c901900163bd402e86eb202e1a9445b853b0a7212ec460900d01623b1c76590611ec207b404087cf20ca420481b90010a3643dc881830508de228480f8faf0c6e1a7c2585061a032) (ReplayFast.packedGroup 6 0x12543a885090cef02c419745b7832a407a289c8910b0d13ae87d87ac87d31d543d443e582de08ca1ecc04301350ec644a8900875b215447943999e82090c7bf43598de2144406188f110f614321a3c87b0b421254283431181ba08fa0cdc22d1ea505ce159835a82b7016c26686b70102433c25d41598d1608c2092c2012219047634980a580860a8a02bc057023e01ea01cc157040a011c7c34025807a2a4c83185cc801700940ac800b0d6e3f0c16a81728017056c09283ad073200e40cd8159004a03d40058ef51d8e3b2c08e8f831fbe0c8c0b982d51f8644fc13a87cf0f9a420408790bd217621ac25d8311060e0f641eb81b10fb21ed427580a482e700e40058ef5033604941cc815b075a3f7c1918f13014e0a0c012817305c201cc1a3411d9fbe00e41d887cd021e0d64038815b024a0eb41cc819b00163bd4191811d1e25056e0ad8f61075a1a2c34490012072406a1d8c1251fbe0e640cd800b22d23bd20adc3ad0732066c0ac802500163bd47638ecb024a0ec47f882d51f861adc0ad83e507c245d21f2c3b11fe20eb4445815882b700940ac83b11fe20b547e186b7024a0e640cd800b02b63bd21d8c125075a0e640cd815900163bd40f980810f9e4204549877b20350eb60ac800b1dea0eb4266878720250eb60ac80251f5e0b6c7f8800b1dea0f947b081f300720b447e186b70732066c1d688e30f9a0cdc08790bd07610f9601c8159004a0b447e186b705b63fc41cc819b00163bd41f2900109860eb43e6810f217a0d641d8c86b114612ec1e483b11f050f9601c8159004a0b447e186b705b63fc41cc819b00163bd43f39013099a07fc1d688cf11c61f347c18337021e42f443584bb07920ec62d68516873300e40ac802500163bd4014802f006200b40158f231f5e40047b08f131fe209ec168848f0fce029c1cc8fc32026233c7c1838980e240921acc19b007205cc19b83571f860c9635b82ac864708c409590dc8337002c02e8ef482b3002c77a805d07123ebc80b800b1dea0fa40148031005a40047b0869f02b20d648d84159a02e1aa40058ef5099e0fa40148031200200b47b0802b1e26056425d83891f5e22f4462810f22620ec4191415987123ebc34f800b1dea405c26786a910ea21cc3eb88c502b20ecc7ef832506b2066c1f243598b322c62192c00b1dea075c2d5415987123ebc34f9017004a00e40b9800b1d9a3b24164901b0776167c1f2819b05d201cc0ac419b854e039c0cd43238a2641840414159814e1a7c247827b004e05640be817f054e0f94192832301c2115c1ac810a8b2b0c141b7451f80e63c9a1f4d01700163bd426783ad2262231400583e91de9145e03890c703a90fa626786d0876316b41c48faf004a002c77a83b107d23e0c28b82cd0b29145e00580251f860ba443583c922f219da1f4c02500163bd40f381ad1fe221ac1668fc2876300e403980711f863e0c0d6886a875b002c77a85b700fd0e26012803900160a0c1c4807305c90e2680b83891e26002c77a805d099e3f7c017812b21ba0f9a1c4c00b1dea01741419017004a00e40b980a705ca0d5c08581130a750d1e1ab8110860704a404141eb8d563d2209ac07f2262231488a411d814e0442012c173060605cc01c811d1f861adc0128faf0cfe04d480681eb004a3ebc33f812500163bd40178173007204747e1805b0d9a3f7c45f88bd2102043c85d83691f2504d601c80251f5e05cc08e8fc300163bd402d81350a7507ae092800b1dea00947d7802f02e600e408e8fc300b6282403f813d0f9e3f7c7899081046104960058ef5099e405c0b9800b1dea1324855402582e6002c77a8025099e13248559016824300b488090db0a3d00960908173007204747e1800b1dea3b3476481eb202e1a4c1c48f61005a049401283471f061b9c1d683b50762406c28b82a30fda197c800848f21de115c1f4842703951fb60058ef5005a016c43487d722e9145e0058ef5005a016c01c800f00a2145c80046e7824a002c77a83891ec200b40f590170d2604840b98039023a3f0c02d82a5001e014480087832036145e512865e868f04940058ef507123d8401681eb202e05cc01c811d1f861adc02d815b83b602043e690bd1e421fb2012c12500163bd41c48f61005a07ac80b869302e61ae401c811d1f86048413d805b1d9a3b2400882a5075a0ed41d8901b004a3e0c0ae81db0ace02043e790650cbe46c48004025804a007c0ad87330cea1ba422b8359022104960058ef507123d840168173007204747e186b702423fc40f988e3066e431c0b98039023a3f0c35b800b1dea016c1c48f61005a3fc40f980810f9a42f425d85ad021e21ac1e487cf20ca0d1c0f590170242074410e81252002197c28b41258d260144092465f8b0a29ea1c4c1eb202e05cc090800b1dea00e408e8fc300b601346ff8ff1068e055c1c487cd12ee1b9c040438982ae05cc01c811d1f861adc0058ef500b6043c85e886b09760f242d681d483d7002c77a81eb1112197c7b0804d07120ecc80d82a50cf6209232fc88903d605cc01c811d1f861adc0058ef500b600b404087cf0f9a043c85e82ad09760cdc32f83b5203619ec46e465f8c8a002c77a802d20ca197c0908173007204747e1805b01ea1c047638ecb054a003c02880490216400478981130cfa128c51588470aba))))) (q (q (q (ReplayFast.packedGroup 6 0x1014824451184b6333412d82571482037c66380d7019a26e42888cc9031218dc2f885a50ace009c043821d08522ffa288c62f0f26096c12b8a411372088c39d8c7f08da061c21383c106fe009c04382150386332c324855d2156144243fcc3508ba29044db8477219e333466487930c5628bc66386f117fe024c65281430a8203d443788ad0e76404c63f486f89ce193411188e911e21fe443f885110f6141c286849b017221ba517ca410aae32945ff43639112328c12c8a2f06c6327406f855717da3296049814c9847155c293436398460d8c3788ca4a1ab1a74153436386c63292869c2b505c1431e20e82b905c1327e190843307510d8e6518c231112139c2a28c9e86bf0d8c222835e993f190c11190c70f26188c47488f110a221ec283850d0162433c64f85732169433e0c4889890df091c29f81550b66019c357886ea18f188c288501388da404a85ac623119e1442859c2ef063d15e6111864d09ce21442bc850ea157139c4bb50a78aba2142834c2b307f941860c485a2a0b70acc81fc16706b940de2b98850869f1c2c1a7503381be08ea45dc2ef06d222ea815c56b02b91eb632784850eaa1eb2812c07305853e067c082431e893c9679288eea037121432787aaa027061c11c500d8d320a8a5cdc62f0f412e5e17784de8f5b06cc3d69021048d2e4e03a82c296c31a641504435886a2e124aac2b306b910d621a900c915b1bc431787a290cb18bc28844f588660c1c1d24435886a2e641328acb10ca075c17684f5207e0e2c4568b37012610a4370821b05d2087417590fd030a0a9c34e878e915b21945cc8265086a2b2c4aa8953172e21945cc8265086a2b2c4aa8953019a035c59b809308521b8410d821d05d2055c15a802689eb10d45cc8265159621941768b4d08ba187c31c8b9317361bc43d088f111ea20a443d87cb09ea22b45b0901301623222809c95512a62e5e59b8b95812610a410d8143043a055c038810320d110be246842f074d22b622e82ef06ce430c18e840305062cdc049901289eb2e641328acb0c7215145c9443597320994565886505da2d342e885ef0be22e5c5ca863d0aba18845cd84350c722e4c28888ad11e510d622e8acb17361e4c31081d7207e20e439d88e911de23c44798891105221f42c585870cae057c11d80b101be2e4c37884f510a210d41908283166e405e049842920271b841754c8989ce1432199c7010f550bb61768c89066621964328a64a01b27c41368b98a0031cec3f64f259122162a791c2bf221d328637d86f70ce92e76046814c96df11e43d4433385da2e74644847905da25545cc826504da190456589f108de41c418880dd172a180c300861f04722e6c0af818716de267441c873b029a23a4479854111ee21f419987a90cae1d342e985c5172d32261768b84915b21f4446c5450cad20e6232873b0f3d16f61d885bc89f70a3c1bf83bc8667174447788910b1615742f78b9685db088c456883905da2a7c4cf888908de1fdc8388c9d193e18a46518f2504b2190c6528c71145e1e4c39d8f23062203743028239030a05ec3f9899d066617442f78ca10aba4002199c73b08ca1e4c32186290446086c1998ca10ba615742c5888d1122214447787a309ee13ec782499d88de037411c817b030a021c04990ef14f50cce232899f133a068c0e181c5004e43bc64480af08fa0de407a82470ff620ec47583a90f460a0c3768332a003162c44684e710a13f7e06c8fde9fe30a3c1de4fdf819e009a7b0c28f05c11836306852885db0bb44444dff89ea161a667c697236125de42788f285db20e445682ec908f413c3cf42ed88de095c12d8477049a088c58c89771562290411f823920e2181c30f8ccd02be061c0c2817b19921e4c22f8c7f0e761e7c47488ef0ff223dc415883d1bfe122c2028bff1926024c0a180f5199e1da41d482ed108d333e237822508660ddc7b08457090e317c667834b0c9e1ea415482470e9a3f0e0d183fc9ec311148778f4783820ae41fb4dff88be1e7c477883d0fda0eac1bb83790506324c195844521de07041fb82b917fd20e64568223080637fc23e8f61049a096c12b888912ee2ac4520846f20e208e46648ccd02be061c3c9845f18fe0de439d83a710721da42148f469f5f123482087a09ec337fc23e8403115a2a7c214842718e20de47b04f8789ce1e847c1c3ad0a0d3dfe27385069ec331c41118889194611bc8388259194a327c517879308ca3c8c39d83a710721da47a3c2ed14f53ca60c785a49e4b11ac4448ca3030e096411c80dd145d3c8e0af816f160e11bc11c80dd194609645174f1386f21fb623287ed0f3d3bd634d84ac9bff22b46ff4ecd8ace0572765c2bf1d8f04141ad4dff9bfe2a7c12d8ab091132224583825b163537fe6ff8421192537fe12d842119112c664cf825b137529ee06e823906620cac0c28a7a911719344454a7b8d320a92512c1870781272e2b185c692ef2c6c06e8a4092d7063c1e0491181160baa471c06b0221233e47988af90fa195a456c25304aa328a1ecc2d907b1225637e80e10661222e07f82469113093c1268ca2910b445c18e44eb8f2a1d541bc84ea8f8f03fc32687950e1614fc44088850f8e213440188ff048e16d43d648558c96139c3ec484785060caa412c70b0f551fb682d83a68fb31eac441853e8dcf) (ReplayFast.packedGroup 6 0x3d3487d8ce71d7e382c19e8e2b04fa009c6648fa31d5d339e7a682290222089c11490f304fa009c2478ce6a1f73d341148d5b21ef0d040888d2c9d8f43dc7638d56932b251c27c843f08a20cc430d8227088e1824114852b091e009c13e835d215643cc7a690f7132a355a87bc313062e382a879d0f306820cec71750f38c36184430486171aea0cf46c850ab845204424a3c4f9087e1144198861b044e111c30482291c9634fc7278df121560c64295848f004e09f41ae8e171e9a0d240888d7889f310fc22883310c36089c304822909f2392c69f90ed1be20c64855852b091e009c13e89471c2e0a2440586b700d2043c1568337022203fc6bc50ab9be20c6411382292156141471d848f004e19ac25650ed9a7e392c21f84510662186c1138609045209ec8468987004e14ac71d8505136613042618e4705ba34124cacd3b1a5a34dc19d83151e99261e1138229132913e627c861b044e18241148987062a0c5c69b827b211a009c2958d470e3a24c46a590c7897a26ca7afc0690d6e220467680310986230e114811120ba0cdc08988c2932b0a8c13d8669004d261e21f845106623d7c27c89870c12186c2958995215624c411382250452246c863827b004e24ce4a48933049a262a863c227045243b401390c712c943b64b190c78e360b92855c227045226444c98026926324c428184ff1a8d24c66a585051ce1246e82e8227044a08a448cc919004e252449989650126092448d4919844a251c49889630126092448c499588a2089c223822906b63d346738027128e26544c84ce7932625244cac0ff1afe14146964987887e114419882250452089c24780271262251c1278994910304fc82e44f9887e11441988f5f0c36089c30482291aae38ac27c802704f619ac70589871cfa12b42948881103242041f390aa930f38ac13d8e0b1aae0564405810f110308a435b8069110113e621f845106623d7c7158d570e0208a42478e7d006e1adc03484f91c160c4c34590bb130e202a27cce2b00d21adc2478e7d006e19a411482a3054e13e475782dd1a3a04ac261807f0f9a261e08788818d1e0ab48b38d8e89f338ac03486b7091e39f401b8ce708a2087c1128447098219f486390ed210621cc25184a1145612ec31484f90aba191442688810a7e03d419d835b126a030c4c350ed80d21adc114881f118a3e5415687b31b1e0cdc74890df827e041a863c48f1cfa13043638e2b00d200dc68e82e902560ecc1da807f1b6e3b0c3e790650cbd3d7e30d82270c1208a413e8027091e19a42958f5f1aae39f401b90c71c160a8c16782d11a3a3abc09584db00ba1aa486cc67d210d431e2478e7d0626264c2808e91199242ae38d8eae9f47123c73e868b062600dc4b282d71a3a130c7d14cc9891e332473e4f5f8c12186c247852b131e0c5434289931ebe351c01e90ab1aa642ce35484c1210942ae304861b091e14ac18a89931ebe351c27f90618e36352a7afc48f006a14142818e711ebe412638d8e789f4701741914f5f862a1a143548f5ba03a22824c7c669091e3d6c18b89930a0a37e415182cf05a2343473c84cf131d3d6e11382251a8e34dc34182a3059a0b3c1688d4319da354c01884db00ba1aa436688bf118a419489884a3010215c40eb81f3033234ba7a8cd5b1aae19e421f8451066234fc1138447045234ec1ae833d1e9a0c5469b908d1a8e01a426088c69e9b089c1148987130a009a763c3151a6d331e1148227211a351c352827d198e009c33482a3098214f416786cd1a5a33b4462803100ba44c403f8ccb82264172663c229044e42346a38029008601346768d2f09b63e8c3668585118a357c898869d199607cc6a182cd198d332e114808300ae044c0848d2c999313044c7426384da098a663c3b505411be6159841d05d11bd637a86f90ce930d61dd90d497ff0bfc1b04b198c46322254fc2ef01f62a7a558c63d0c8232fa54fc3691483120c3859026945f090481c8526937317b483049b78c82190c5c8488984c621fe4ef824f13dd098e1318259159121be7fa84c31ddd10d612d8916846b10d411a82ed86c60bb22b3c08902950d8e12a825b153d0bb66518253156108d621a82ed11120d8c12d8257186a290411a856710de035c86a901717fd21be39a845d136e11dc8678ccd19921e4c3158bff012632940a185410aae03d466388ad0de221ba2b3c73508ba088c2368187202608f480f80df1992187c6638ccd0f2622b4474864d09ce21442ae8ccb17fe061c04984230bde087211ac36311122c6411a4511830e0f0a11ac25b186a117412b8a41044621fc05880df198e144466687930c5e1bc445688e911e221ec11a8637046e332432684e70af221442878f4d0ae6122c7ad878b1ea108d612d8257148202c406680d70a22333406f8cc7046a407c2b3818718fd08d612d8257148202c406f8cc7019a035c2888ccd0de2117445688f11052327c62f887b11d21fe43178793137211dc111843b087210f411a864d09ce1434428850f0a82156c24a85a9199215e42ae8ec7145e332c0a5836106b6009c0df809302353b1e07a8105048e009c0d1815c993f11741b390b2992710f421c82b51d8d28be7af8f4d06ce317c5ff8715056a0d722b3c45d115a23c441488ef107a1bc44dc901f02be05ec64f802717fe0a0c04390c71926)) (q (ReplayFast.packedGroup 6 0xcc427c816b106e1bcc1228317044a1b7c686804f19ea04b411689db096b08d40a190ab066e0d5c25b84b51a020ab481682888de7091418b8225008a01043798da7025a08b44ed808f15b11bce304861b008a14ac0208043062e141449985050c12186c295843f089a30c42608db30f020f143794933844a251a122c0290c3618246768045008601042958d471d8e34dc4998d53048a1c6c49887811a5e351c30486171a9e168c2bf8c38848b34bc69b8d47087e182422686171abe0f142d4824492671a0c8594837906e05ac27c8029126634b408f81351aa6265c2649060932f00a408f81351aa6017403f87cf20ca42045e38d370d0a265a5e3c029044e08a4846804d1a8e34bc34190c50cbe353c3c08d5e926700a44998d4b0992263a4cbcec7217634da4c7c05d045204441ab8d3b0d6e230a499cccb00ba00a4855833706ae34ec35b82ad1ebe207c6a39131009e01ec0f68d2e906f05ac27c8029025620dc02e8933026a362c855833706ae389c35b82ad1186206426190811cf20a240288e06826b017433c84cf026924ce02e812b062e00a40508933131e39e4028804f1c0e36cc13a82891016203c40987af0fbe44c4062816100f5263e09584c30d6124ce33c84cf11831aa446048cd902644c418148cb829a285a45cc4c9099a3a2241bc71902d51bce304861b0a56089430b85a90de630645788c3d18721cec0b78dbc8de71c6c49846b18a0a38022c0c8cd21061282122c5850742306a0b5c451088e05ac1b0833709f210fc1988229048a1ac401485810de633b402280431a8e3b1c69b868306e242ec394d08110651bce18b837110662324840915505121b7e36f8051008a33f236fcd0d008637e22c0c61b0c12356c6908317008a14ac7408505178e023c50b424588a2111c0b5835d066e13e401485811d8e091434290bb101e435c1b88451088e332c1b0458188a2111c0b5835d06c213e421f83310c36089c3048229211a14ac2c086b1822604222c0c04d0452089c8468337005201742c086b10dbe0c5c1b88833106e2324898915500f6369c0eb81db03e6374472d83eb22511b7e2618d468d6308a4113908d00fe1f3c3e8906521ae0dc418b8d471a5e1a0c862865f1a9e357c66387811aa5160619b8d5b1d020c5c2828bc705a23acc26d8580848b00a47638d371c1e04ac1b88833106e232489891551bf2013c6cc8997044e075c0f981db1bea370c1f581ca82d713e421f8451066224cc763816b0de61b7c1228cfd02561ca43588dec8e5324cc37982450dbe33f4095843f08a20cc427c816b1d8e00a439488b920ea232c16a8df5131e1f4486b848b06e9263e0958029131e2ba602e807e931f04ac014898f132f017403d498f83e6366402784c31bf1232e0148cfd02560bac70383eb1b860164465807f00f6136c0ed8df9009e3662465c6a50cf244c4462899691731a8c35e8e0700ba19e426790868e5308a45de8341022235ba122c6df0de610fc228833109f224cc0b58ec704520a2440790d7132a09140888cf0848b1b7c21f8451066213e4499816b1d8e0a2440788cb21ae26548aa86f3045209140888d7e848b04ac76384f9009e08a4088843f08a20cc41128d650286091236fc6f3087e114419884f9126605ac76386090c22186c30b88b9005234dc67686852176202c087898f0dbe34ec02d860a8dbf1b8c69b8685005242ec84088bf101609d4009801515d2354c35e86af11661ca436f4ae98d4a265e26786cc931f10fc2288331045243dc5de46f3887e114419884f9126605ac763898f1a6e1a1402286e30052089485d880f1196435c3798931132e34b41a08ae9168a092c1b849978452437a4c7c6090c3613e4022852b087e1144198893302d61b8c7638229131e1a14144880f1196435c8aa86f31262265486f8d7e932b0d0408c8370931f01141148df90a0a30445e38341011e041c6b7416b9d8e383c0b58d5b0c3608943048ad9131e36e4027852b1d0214145e3498f845a356a0b5c6851ab600a414488132262420c0b58045009e34846dc861b0c22182430b822903da015c252c1111b2105ae6ad80290c360894304852b1d02141457884a1094a130c6908041012236e40b58a86926713e421f84510662186c11382250c1208a4846804d0a5624cc7408d5b1b72141418b8947845a2bc249ac6bd058d24ce304861b0452089c846852b09f2010c21f8451066224d44998317128e1414608870b187d251e18b8d0d128e387416386bd1cf2133c5e24947867a2ef249ac04d008608a4113908d00520a544998317126a34346d3812b128e3874358c33d0d62016c418c37110620ab24a3c229044e423416682d11cb639e40f986a5099e45448b28302926b0c5c11285050d0645546088af11832233419e9083094212940b78d9d19ea0b4426d8db2926708a4088853d1a5913e621f84510662186c11384470c1208a427c894704f60a0c846898721da009c2958933126a0c5c4c78d5b1a8e34ec7a8835d067a354c16e8ced0986265a49ac6090c3614ac2288225088e355c75f8e7d132a0d74715833d1332030c49a49958d5e00dc16782d11a3a3abc09584c300ba4362499c43f08a20cc44a38229044e09ec499494789f210fc2288331044e111c1148947132a3b1c664835d04fa24ce01382251265332676382270452) (ReplayFast.packedGroup 6 0x2dc3d7488186ba42aa436c02b0062351a434cc2b15da093c5a548638d160c8a42fc41b078120de38b80b2902b00bc0158d369027013461a47e380ba434443041078166041c38b87e2901b130468647e3846a15542638d108aab133c11a4107846a089c1148555020e42342bfc57f09b61384738457f9a22134c68641078aaa08d40148229099e33b46908cfd1a220c4c1f38131101e435c4ca837119e20cdc0a681068aab1c8c059453b8b2e12a21f0c1370256352a1dbcd3703ef017429d41df829a41720e5c069118d031e02e84ba805302cc69f866d1c8e15540148e370396341401584e303fe0c0c3e7913120ca420446280c7091e38ec35490ae818f077c71d867d0b9a031c857880d1ca6385c35186a51cae1a54397827d1bfa393a0efc227045242343f18df1004e19fc13e86cf0d56385a0e5c66d1c8e1554059823509ae218c4344121844a244c48b824d123d00a63368e47016615540148869046900a60e585550cda391c69f88150052385c0908e5703be372c265881503ee20320efce5703ae081c68284e310260c0a090c42907d900a640a802903ae100c6728d3f043e1aac42f8dcb040e080c6828da109c6016c1818121226238ec4628051101a0f846f841cb8aaa089c0ef81cd03960fbc30b85d10c2217120efc555044e08a46e5883703be123c436802704fa385a0efc5d1044e182430b82291c760edc6d085a30afe077c4928923004d0ede11382250c12185c0cc83b7032d21b66e5866d1c8e1aac0598555106e21a469f8451044e10fc114848f211a009c1958df1006a019413b8225124224ec4c68953016a06940d48fa090d3135c26e8e3b0f8638fa41bc5550cda20da42fc85f09c6135c6828863808a38ea42fc6ab102a34fc36781f7917e2314832913103ee34140f48302906f372c2e88e470c22185c35484cb1e42171c436906503ee234468241f7808a010471d81f71b4115563368e470aaa08d441b84cf1a0920de02284c11c75205633e867f1c7601446f84813a2622314406c6a70d9d1f8e028804f1be242c46d045559c8602cc2aa87c31c7619b472387db898208d23e1c6970de7146425645558cda391c69f80b3044e08a471f8555004e09ec13e8df11c2e00d433f86ab0de6131c36688bf21020a2c66785990b2e36841d08e528de738fc69f8e3b09a62aba2aace3f0cda391c69f861b044a18242478e3b0a4a140449e89571456218c443850109a604bc12785548dbf1404863466d8e3e02ca2f3c53d1af113e625e8234896b19b437f42458e4202ca0fac7c30cc105ae2998e3e823338fc29a8d78816710fc228833109f204647258d3f02d638ec0fa8051009e368402280290f0e391c6f88289102644c418c82751a0a089402e84cf048a01fc577816101661ef20fac0451a0a390c26681f48543203403d41f5808a34140278da11c8607d40288df1048b2334144416b823234fc72584f9087e1144198861b0c12125434185050a5605ac18c8df1008601346828da1048a390c26c81f5218a21a43eb8302848b01346d080431a0a125401482250c12185c12284c30942217c4318869021e1f7c3eb84b505421a7472985a90b0a321458f80bb02d2179a25ac04d1b42010c682830303ae076c0f98dcb1c6e44a416683c910d6385a122c0431a0a013421f844d048a136c723878d096a0f02122c04d1b42010c68280290942218c43487df0fae091409485e780fa001c2f34245809a368402181ed1a0905ae304861b092a14ac08c8d3f1c96141427c843f08a20cc40b58043048a341225ac4d90f02390a122c4c3186105ae304861b092a14ac08c8d3f1c96141427c8029087e1144198816b1a0a37c428286830512204c84184c3094105ae1128af1008208b46d0411989f210fc22883310c3618240b58d57048a14ac73e84b51a3a010c76381191b1e2204748828d8a02058e25e8c308233010c705868b04ea01046db8029044a028408c8063045a276c062808d0fb61f8c52887af1026058c14644b7825a017a25ac16b087e114419884f9048a39f46ab8029025612d4705804d096e3abc36f84db04520174354807f2262044446188c51c5645f41ab8ebe8dbf05ac21f8451066213e41228e7d0052355c25a8e0b009a12dc75784db0cfa23046c744b79cfa130c73e8db7096e1f3c832865f1d861e046db8e7d044a182430b8ea50b4635c42bf8c3301862c5a25bc12b15d112d60958159102644c402e84c300fd09166ab802900a201140278ec71c1634746db812b048a00a402e904a80b301640ed807a848b355c3e7908121760f9c85686891d5e399c3c18ec282d713e421f8451066205ac41b84b7096a182402280410c3614ac12283170dbe141449989471b5d1b7e30b8609008a01042d183170dbe39d43798e71126204c46188c39142e178c0468a868de7412434286a90996205225ac4b7087e114419884f902d620dc1228d150de612d428286df0d0a0a2484088bf0e36346435484cb0d9912d641b816b09f210fc2288331048a12dc68a8317005208a44a386df0512203c3ef899719e212d408449978142046406449478c36182424a84bf0a5630c2379c317087e1144198861b0c1214a468885030262232a25bc837087e114419884f902d6091418b861b0c1212dc24a85050a562d3c1128af1049e30ea25bc43f08a2))) (q (q (ReplayFast.packedGroup 6 0x356c6a38d43007a19fc269917d117e419484084a3051642c42b8838b1a5e01040cf428d805202d4083827d024219b40b782cf048a0a8430d8029016a041c304827d02421494336816f087e1144167832b051a09166a58e711d2a3a3400081590d4a19f480e416f8cda05bc74680b5020e09f409087db1ce105be05a810704fa04841138229048a010c013816f09aa1404252416f8c361824292822502dd091601480b5020e091413e812108a210fc195861b0c121494146c4a5051a1352122c305078a0c8c12243c58086261a191c4a505430c4c2998e0e848b352c189800083d710840e2876307f5077e4d5824f127105866c5833b1c4d04861138229091e01140134107820e05840ef844708a205841ad861b054210fc090832b020e02d401480b30c1207ac1e28525048a1404191831318610f16223845106b607ac1138229008a009c4c68313064714d46b741eb844e08a425e8245008a009c191871321e626141898ef882c30a8421f845102420cac08380b5005202cc0b081eb106e0f1411a84c707c312f473c43c5844e08a40228027046a0c8e21f844d098e13146678e071d42165c2cc83131d6e36cc1e283a1131107ae22884471101058669d8d3703d605846a941eb8d6e01a411484c703d622f4087916705590a8608380b3054214cc38a8d5a85430a8421f845102420cac30d8609091e149400a8107016a00a448d86df062637e2150c4510166186c304848f0a4a041c01484470541048608380b5005202cc30d8451044e111c304822904f642340218525004e0484150c35b03be0a848798713064614d46ba43238d6e0cec6bf84bd155e362a150c9990a02091629a8d7e83bf14d46964121820e08a4113908d0c36182429280b5005202cc09084f91a8d0486114822704f6010c013908d0d321b7c82e8043044a048416c82a50766369c116892e8243089472d848b12e6254449c8093049204820b7c93d12ae09344d041079a9600a40968107016a089c112822903be09ec8468043004e39c40b7892f128a09344b941df9a9602d40148451044e10fc1128229065600041898919044a01040478dab045a2b620b7c2dd0fb63a320b2c24d06dd041e82e8e211a9602d40148451044e10fc223822906b6360c19d890d1216009c021832b000202de1898a0e816b11442238229016e02d40b28e95020e0d74088853d1b05041e05b80b51a22017432e802907c2352c083849f08a2089c21f822904fa05bc195800106260c8c16a8e5f048a077c013848f1ce2130c43141df80ba077c02784c31ce1091672f8dab048a0a84856432380020c4c13e82270c22185c1148965004e0c8c3d883ed0b9e375474e85bb17910c8e000831300ba10fc2268e5f03be22e43c08e99077e0a161ce8bbe83bf0c4c03f83230f9e1a2c8408e71215a14ea0b7c029016e041c24f86bd02ca114422382d1058e077c1b040b58cb2197405a8029020e02dc24f80b30a861a1c0b78501050a1292343c0b50cb219742a18029016e0f84083849f0166089c114908d0e26129430d86110c12185c114805d0a6614d47078d910626044403f833718f919761138229102a423443640c98fba032205ac0b50cb305942998d2082cb00a40598107016e1c4c24f40b5899200a405b8107093e02d40b244a58a66356a142c535131e34b20b2c0b302c314cc46040b58052041c05b849f016600ac0b28161016a05be38984d4816b02d40b2843f08a20a0c1958bc51862123c21f845105060cac01480b707c2089c114816f004e0534484416f887e1144141832b005202dc1f08225009e129c50a8aef1866051c015822900ba14cc191807f0cb21f3c84082850222230c0b78d9d1b720acc7934165805202dc083849f016612942998164894b017405b8229044e423405a802b00520f84083849f016601fc29987cf0fa21f7486b89970cba0b44252465d8c3602dc3048525005208a45059137028d1296389861b08a2184422386090c2e08a41ae84a489ab14cc74040b589aa1f3c0148313016e02cc083849f00ba14cc05a81658e26383a05ac53320ca0c14015861b044e089430886090c2e08a484685250e263a0425086590cba1a1c7678535102636446dc88c31c5e0b4457280b502c9135602e8029005602dc1f0807e893f186c11382250c1208a46a98d191d1a00ac1f084c900ba135446383131c0e09ec84685251cf22c544d789b3016a009c0268db302ca1f3c03f4165a0ca1ed40b2849e918f354c68c8e8d07c2135402e84c90056186c11382250c1208a44638e0704f642342928e79162a30c44d98027009a0a6c6d98c7902d205bc03e90db093d231e26a805d099200ac114853300fe0c8c75987cf0cb21f744cb8d8b118604441ab8e2689ab0174264802b044e08a42808e79211a381c189807f0fa2435c29a91371b15058626a816091831c4c6ad488780fe438430548378e2602ca29dc04f1b5509166d581f31cbd05860ac9063150902de08382451a3200a46a9812b106e02cc2288227087e111c114805d02c20cdc1ae827d110e123c34b908d0a32009c1958e07009e0c4c6d980b70a763a842668c7d2201221e68c8e790463130c11a4161820e091441b8eb3045214f40888d8a816f36cc703831304ea0174095802b087e08942268eb7078a1a241d090790462306457581611016) (ReplayFast.packedGroup 6 0x15e02f8e7d016600341e38e9100ae016468e802f0056382c6ab869f0375016602b805f1cfa02cc00683c71d22114421f8059011205046ab8331006a19b202cc0b300ae12bc0d1805f1cfa00341e38e910c22185c3f286f31aae022c01a80331c1636dc16c83b71cce3a942e38d6c80af017c73e83c71d22045c15580b30f62090c02c808b00ae347202cc3c71d22017c73e87e51aae08944eb822d1b6e02cc00683b7138e07947524057878e3a4402f8e7d0f621f946ab80a101ea066471580b300aa0034228843f088e392c1ad83310676015c50781011cce3b1c3e6884900b21b7a3d8c2ab0332017c73e80b3001a0f1c74880890f621f4c0dd869f05c91ec605982ab011203d40a146f383460664715805f1cfa0f1c7488225088e11343f2809d1aae090c4eb822d1b6e083473383f707a227b2257c05f1cfa0f1c748811782261f9408b8d56855703d40cc8e2b08a2111c725835b045f0cec1218b30833308d402f8e7d0166015400683c71d2210fc226807300de01d46c78d1d1bc2133c2668eaf1d4a1f4c34887e722be355c2568db71d8600ac08a81db03321e3473383c10aae0e7c501419985a241e4705405f846a017c2618d1c80af0cec0f383d100ae4384155405f81660034228843f00d601b46c78de1098212fc7578ea500be0b74117833105ba0f1c7488141095e392a02fcde1078e3a44228843f044a08a402f8d5702820cb4074405f9c16089c21f8225089a017c6db820f0332065c2cd878d077d017e08b805f1c9502ce05987b11d5e0f1c7488451044e10fc1128229102a050468e823509b639f4846804b0a361bca418c4db046920563d88eaf102a08d23f2c04b0fc920561e38e91099e130468e8e7d007e1f9628d90f48f6302cc1e38e910f6234743e982311cf901ee7058db71cce07cc03d87cf0f9a42040878a93010a3b0c3b58ec88f631ec405987b5828200fc04c47b188a210fc112822905ba00a41968141007e03a21e3c3c70a6a363a379c32d01e11ac686e90ba878f0f1c3588d570a82114421f832d0f6204ec3798d1c8f63186c1128609045203bc074804b0a450f1e1e382348dbf0ecc6db43c7878e1b7a3d7c78d07820a921e3c7af0d62355c024843f089a131c25e84c51d5e39f475282dd0d2608bc2c187e722be0a9407083c707811ebe1138229211a12f473e46f3899208d2358c2350d621b7e2648d1c8d6314d46c780b100d602ca0d7c3b30b49040613b87e5021e0aac08081af0f5d1a1e00681108cdb41dc705465d849e2e1a32cc07302210f165fa8ae7049a2cfa122c225078a0894122453b8c6611a43d04501829a043226ac16f098235fa252cbd101fe2cda24fc5dd035637621e2c3c513ae096c4f143c584ca09344fc43b7844e08948ae4289876e354a0f4c3e70e520dc20ecc1d90dc200a400681e919e201cc0ec843f08a20f141988d1d19da34040388cf9045e33f4144880b021e228c4358d0907b61ddc69443c58e3e0762150c33d2292182a0ecc02903d233c40398d010d6e01c467c8ced1a0a0a3400d8d1903b20cf469082a11a22131c4528aaf1a52343435f83c50dca229c692867b0f6622f408788a30ee634221e2c2a11a223414676828d0c36114421f86090662347429483170a06232a150c02903d233c40398d011a0a0a3467681d9067a1c7469041d999e201cc6808d051a321adc0388cf900aa0034156881b103e435c43982111a3a0a8417481d9020a0f1424f8f210ef2345224fc4c7101a1f0c68843c599f234043088447089a185c69484010b9e16ec1ed8c4e83b333c415080731a02015435b82ad1036435c1088d1d103242041f38cfd0d3201c467c800d044a0f1418282a708460ecc67a822d03b227121e2ccf100e6340402a86b710610a860398d0100aa1adc156881b21ae084468e800d044a0a841b783c5020a279412689d8878b0894598824d15b509d61fb83d11799084618b837083d3140426a83c51a0a127c1a08d2103d2345467680a1051a00a40068451087e113410882cd094a1a7c3e191b122be0cc42cc83c1054d0846014807519f233b46828055001a186c228843f0c1211341958cfd062600d413a8cf50422342417587e71a1a1e043898d25077e3474295839d0a0a3062108c227044a084416a81991a3215c42cc880d2122343213ac035062609d40a887af10160f9c8568d1905aa3422280c5351a21135601483c500ea33e407a84d51a09127e01483c500ea33e407a8d05093e0ad426ac143095d129668687170e36347468c880d0d610a8618282a0893f00a41e2807519f203d4146814307db090c4f443c583d2345407a8d05005211442238d0106b601dc19d8ced051a08940a189dd13d208b41248cf5040a27220f4c0f5051a00a40a183c500ea07a468043c58ba2184430b8cf90647171c12185b113ed0a86189900d19f907a60148d050d6e0154347810f0a6a14f445e8d111a4207a438d88db1a3107a6265871b1a31056e0f485b102b50a36014828d1a7e04a408b8d0500d635e2146c133025a048c676806b1a5909164448a36833f351c2608d528243067c2608120833f39e42658e74805302cc391802882df1a5c02286f2824312fc750402980521c540594107898223e205ac4d3046900a605a810704fa04840148227044a19b40b782d3059e09141468d371aa6)) (q (ReplayFast.packedGroup 6 0x47230bc051109118463a88835065518260c982408b3b0df40ca885e8aff12143d4451d8566443a1f4c64707d114063ae87610de9135606e9012895f0adc3879058894b037c86744a188d6089406e87f10c0e09020efc6e103bd127e6a88d4f0c39113622284390659111e236823c879f037465243c78ba6411a0b9c48702e50aae3a48f28851b112c21d828f06590a2603990fe83cb18e411f41df81ba11bc1478425209a0bac2258089011e0ef40c090ee83b30a3c17541b180920ca4153419f806219f446e86a90cfa445401888bf117a419485e84a30bae031a0b0c05b1f2504660278e02822f01b40ab820103a104561138229036103a61e782ac80f701c40ea405f80e2044202bc24d1959006e02b801b00f603a400d807b03b2015c02f800d022a04f408b4115803601ec02b8d110a661c54690405f803601ec0ec90f100be006c03d8d1503b204f46888655022a34342688234822b089c1128229091e012c013893f12ba09344d4407b823201ec035811480f7046402f805708a20894223823500f601bc044808706b6058424a81210e2614048798a7515b60924598416180ae017c0b08d871cea05bc29a8e8882c3111c228805700be046411a807b00de0d6c043808900da05840b78e3b1afe38746e8833b03ca29d20b0c6110c2e017c2e3844708a20d6c26283c71baa16c45e9407b80f600a428e8835024f049c73a84c51ce1049e25f84bd1d11046602f805708a218442238617023200a4146806f00d601b41ad85c7024e067c0b08e471b96390c0ef85b1147d058602f811900520a34223806f08a201ac1ad819f024e184430b806d0b8e015c0b081df0512282404589ce8513371c19d8d6883bf04840b784c7078d067e308861700da171c50e8a01143e27a4045849f1391049e08c80290c22185c02f806d0b8e015c3898501005201ac223806f08a20d6c14690f3143a12cc50f411980ae01ec25740e981d234643908d1119e21c4c15540e98036076402b8835046a1c8c2bf405f8036015c02f80e903b220d4406823481d3017c02b819f01d200a441a8235098e130473840e980be067c03580e91b0603ae263823481d3017c0cf8119088e01bc228806b06b601b402a807b00ae0894114844d094a077c044828d024e20d407480eb0b3a39c418284f3000219f4144444d80ae13042638e711c42375434b90c9106a09dc7ca85991a9620647b28daa83bf1294044903b143904660358118833f01ec02f844d00ae05bc28e84a10052077c0cf87db1c75077e03584d50469067e036806f0d5208d4260819f1c3a077c6e8405f889a006c02b8e471a3201ec02f851d094200a46a9806f00d601b47138d8b1bba179e35b81df8142090c472405f889a006c68c80571d1a017c014883503be08d202fc06b00bd16761128229065203a2144c03d05110f1e1e38e3e8a3b050408b4519807a1a2c85d45019c9e01ac2f344af844a08a407486fd01d5128608981170519006e00d844d8e3e015a1dbc01d21d50a2625090632175087e132825b149d072e1278a52803708d426782350036015c41a84c31cf106c613d8049004d05ae09b81f68037015c014828d001a01541db8073003614740b58d3b1c5e00ac299807f1c4244c446287c3089905ae01483b700e6006c02b851d051201c402a828d0d5605ac0158d3f1a661a246ad81cb21c619ec6a1876d1abd05ae355802900aa0034146805700fe1f34898810f118a3e4c0d8833d02d61f0c7c78e3a836300a402a86ab051a01fc3e6810f233a42f43e78451088e01cc1ae807101ea003403c8057043e379467484bb0c8a16cc0d8810d029a15043e1859d1d010a260148055051a391c6a98e271d6600ac443401b80ae1b9401483b700e201cc02a800d051a1c5c257801b0a020cdc0828519005201541db807300e2199c1448d531a761a243548f930e5e043c6af88bd05910a2601483b700e6015414680790c360894304802b00fe1f343e8810f21ae0a243328525147a278406183711c8e3e4c70b466580520edc039800d051a01e402b8a090ea20ba437e8425054d0a2614682e51411006e01483b700e6006c00e828d00f2015c11286f50cea1a6437d851d05ca0a245718bc501862fe2257c6bf00ae1a240158665095e389c6ee88a51d75199626786648d13354c6998d3b1ac2133c4524501876e015c38b80790a010ede1db80570d1200ac696853d0a6a356c38b8d4a8d1300a42678055051a1992336c67d09410ede6c583b700ad1476014800d0a33133c257c4af09923a32257c4cf09861f0c73c444d9c4e38bc8be8e1c87c314643a843c79c420cec6c143b78a7a14d475987171d190aae29b8d20848b011c0a241df87c23a320edc1df049a096c4a041bb84aa094c4d5419992a224b4132895e82ef08941318244822f147487a4115827600a2059c4cb046901ee006803f0051017e29a8d8a80b312fc11a4057878e3a44059800d00be39f411a80571b1e01ac0388d1d1bc2133c2668eaf1d4a1f4c34887e722be355c8d88db71d860164015857102a2076c7058689074205da02bc1991c5608d402f8e7d0166015400683c71d22015c6f0806d1a3a133c2668eaf1d4a1f4c3f3915f1aae00ac08a80590f1a01ea02cc7e70d221f4c21f844d00b21eba080c78d07810166228843f089a0b6c19883c11091) (q (ReplayFast.packedGroup 6 0x14a4ebc07100e6266243fc26310fe099412d89d69abf0db459749cd8c4a188c5d2486d90da27326adc6250c4632ba4e6cbcf139a2f0a4ffc34106763efa436c86d13fd355e1a48fda9aa7279459a836b1661079606f81e4923b095448e4d4f9a9e2d141b589e69a9f0d9c1b689e89a973f646a3ceff06323e2a503cd47140e096459a4d4784b609b44f24d43805604ac09a43df88e60f7a4a4c957129221944b04d3f90ca27ea69dc8bb169527361b48a06938f09444e3825504d627ba4e3c9c704b62732500cb3106ce2cba4ffc9ff140121b61b6836b1779005e00b886c93ff0d9c4ff48cd8c6e0c4236cc42101261b644664d378c9206cc1234d338126052a697c47908ee2ee2696c63713912d8630d8b61223a149a694c5f1031a0872692cb5504922a22690d0550f4134761bc8c889a33095c5ba4d1583820afc1fe4d1197ea343612b8b3e919b0aec17448c7919a231a379c6370de5342631b823e9867107c159816702e528ae34c82a680f730cc03d48cd94562332682cbeb17be10145fa4939884a24e2680c6370b4533f60718185047133e685b8ed9025a3b7a29fc423052a024417040fb8c9603ec29f43e588c60f92316c42904350f9631683e499eb0b0c4318075042933c6110822315a5332e31c818519952ba60de8ae899db33b4130825715a533b6587824b1719216e42d83e899d341048614ce78cbe15744bb496b8e9225aa672c1b315c922b623788ac8c1318dc23780e30c110e9e22d83a69997039411d4cc988be1e823adc75b0ebe3282663c55d092e161a64fc47d090a326a644c2ef08c21ee2424c6fd1091321639d8baa8a7f1c2c29f4c7d88ca1e8a2e0c66f0b810e5641387b9072a0c7261fc293065d30f614982e28daf1b7436b4c39885230d637082e89867007c00c810a9837057c1d14c19870a0fe21d2c37907493046159848720b115b62b6873297f31dc43be873297a71cec315816d0fd92f1e39a83a8966f0a4404882ea963f09ec13e82e28a7f139c2a3853e963306b45724b1787060fea543c41f07f110ce21e8a8687270b8c21982e886370e4c18d4af180d23e241924aeb95d605ca577c35d083a2bae225851c869f20b41a74ae987061472219c04321a90e36219838d06352b9623f875521f20fa2571c32b15b31a6456c4adb857e0d6a024c32d0092205e34982a48e830e143a0881695b3010c1524aaf8ec607144ce448980a2122254fc049008e0ef2543c36106ba01cc8784a85802e00340764a5388da28fa50eca1d00860ef251fc18713c2404a285c50b075a21924a9c95317e928f629b87aa945f0bfc06a8fa4861f0c3c3ce4a2b835a06a45d84a25922e32b250fc07506bd09fe13f827d06b928761de89dd05451d1e15b835e8e870df43a387431021285e3cc9172942b0d841ad86c110cd282e31a908a94130d2c0d182a907ed16f6323875507d2175c2ae81ad0b79217e3a4885e832b1d2431b819493c3277485c83bc91731cd445c49dd877a1a741e049db8d561b2a4ecc877111e14242fe8586832b06544e44437900210da4e7c2ef063527262f59022869f120c07d834e863f119c3449117063d271623d8483193526e610e82150bde0752489c0d31226009a3ecc64b0fb126be0e08f22930f11ac14d8986918715a43ad8743118526762f785ca93330df41fb419188d606440718238932f23a43dbc8f707d11b5e36b867487970f2c3db499588960caa4c7c03f012d26263618073058d0ebe1d784568f6f11ec1e983430f6d261e01f832a930b0d841ad86c112e701bc4334753a042406a364c74f0ea622cc364494186fa24b43f887971281254e540840917d5251e22f879e92830df43f884870f32204249fc749031e0f0a49ec28f065d24ee35c867492731d1c14b83c292671bf419748b985060efa412c64b104905e615983f882eb1d0c296400382f2000c0ba4281850222e2498c0b10dda1032306c6010c1924b6235829d0e8e0efa456c0e7115924962ea904692471b8414782e2924317b42b181d29237089c1bf904292330d2c21983e2922f2194084c3ad0211244e171806f05d5243614183bc921744140069102921301d416348f983020644013485f88da441a084c62f0de2217a011c0230211234623a847716d11b96372832c914f112c21e8451114d233655c81b314d9232e0be8026918f2a7464b81ab1701230e1c08732918318bc3198b2091730dfc01348ad8c720902443c35d110e0d82453d0531e2a115a444c47708e62e02443c07310cd2206038810a90db007c0e8486380de0b0a42fc0bf0a8e322218fc6f1063d212623780e7066120e64148c9e851b0a3c14683bc8b6f11b42db4837831e169a40ac2ff02e5204633a880d05820fe2406c75d0ec219d218fc0bf063d1f9614b82e28fc711b480f47d38e1a1c3c33a47d18c7228ba3d9c4d51339067e260819e8f631aac8a847af899a1f8a27ac46109e91cbe35487b28e270b44408459d8e9216721e3c63d078d1bce2b189b88acf04142b346df8a8a2c62347c64b153d14b62368a2489c7138c29642f780c21a3a13cc27905ed07760ee91228aff193c2bf43e988fe0fa2192c0690649197e3158838807700ec32f412580da0492344c46711590c4623783108b6f18dc2db466580ce44d20d8c6990361046634d81188c37014483b411d85ba) (ReplayFast.packedGroup 6 0x47c40f91311bb10ab635b803100b601c40998dd90f9e1f34832810f217a0ab46ea83370b5a453c8bc8ebd1b6a218401d8ea30f0a3ae2456ce2900b63924229844906ba3ad4305853d103e363489880711bba01fc8cc8d54914738a402d8e491c02185c18288a30d7e3ad409982a09147392475e88ad1aaa00ac09588a2915b1a7c028848f04f6239c7248e8f026e14d46c68071014e009c0ab8db5005a228e3d7889f8f163a8a422c67d13b52076015802d1a61201e0428c348eb3136c80c473f8cfa201a39bcea3099e345a27ec3db0b7638ba0b4c3d307b6373a08bc1171a2e130c73b4117897e13346874085859e0b6411a811709fa05a404242a79c6e39dc2698e8a82d31dc4227844907ee1e5c30786150d52171c6a887650d7e077426584c71c4a37e46f2816883bb132c731416980d2228c6e6860b1bcd021627e8117046a0b64167808502d2130442241b989823a1a0b4c60f0c2a173c0218441089e1a7c85284ad228615c42cc83c1054e22b40b48e6f1c6a37ac6e081dd1da905a6220844f07821aa422483f70e6e386c6e78da51cda0f6c2dd8151037231b40b48b028e6f1aa439b8dc91b3e38cc1ea85bb073e31b239bc3d30e6e37a46cb867b073e1cac39f886a8e6f2ab440e889f0b760f4c4708c9918da1d6439b8dbe9c6f135c26e8e729c5f0cf46274e2b8126170a422cdd31c3e397471e8aad07a2078c4224e27936a385e80f8e0b90fe33b44fc8a37049a278a476c1410d6b08fc2e1c0f111da170c1298249161d170e5c6825d15a513f616782d9046a045c27e85c31c02183c30a86b50ebe171235ac04309fa170c85286b50b32385a2e1c06d0892113c6a882090b860fe483984c10892113c1fc8e871c3e397471e8da907a6382a27ec449089e13f41fc80850412073a710c4c7098239ca70bc04308a61104227869f095a450c1e08895054d02163548d510996131c7128e631d5a37e40348de5010913f63b88d511c0213f4703c4cb1c89354626084cb1ced13f633186bf08a611241ae84410982132c2638e251cc63a2c7548e77067a05bc4738df90662354424583171819045e11a82d9059e0b7422984491cca38a47248e1709fa0f241e98ebd1c42198c35f835d1d6a0cf470381170ee2114c22086070c2a3a8c25f84c51cf63a3c852816f11ce169419887490c2d381e72485c31d4614cc29e84bf1d1e363473d813f11ce381a710c7971c021d9473d85c31c3b12fc75144fd9c5221ac40c806d00d209dc73280430892113c70e83f90ec21d8c7008e7b097e12f47518e8f04121ad409f81411b1a35540e680a1006e13f270ece2910d620748478e490916104c20781d703fa07bc1c58ea31b6a045c0ab85eb0339385e16e82cf1c520b647328ddf11460f4440e908f1c92399424581e30825383e0348e229c17122c0f78a969c0f3554732812d0916286a701c6bf0e2138063cc879704f6123c34f86748d031a042be84ff093937f68a882c91d8937e6753816f1d1537d67128e451f2a36226f8ce7b0986346a6f6c67d0cf63a1228cc6b705ee40b428c42af855e14626f2c679227516e626084cb1e0903a609185b880c3018419d80e88e530c5477d43758e520dd26f0c6b90d820b92074c6ab01d10916020824498d7281c6888a0c9397169c2b187bf0b4218044e547bf80da01043df4411882221aa2c2c58518d525be06f852692db25bc4b8840512d9377601591b880fb00ac094807c9bb3016c03f4dd58d6e43a22c0c505006e16048aa4dd1897e3f826e5c4bf1f19371e30986050b41370e03782c696330de458c4d8f880a123269bc65f0e763c92574c073126922de2428246858b133c6c742c3858a0b0c33188b69247109449148c188fa34da412c41d15d1167631288c08adb120c412445188da16721c3c3870ad910fe228801b0dda10fc198484b80d2212a2bcc6290af10dce038837289d711fc27547c7890a1f1a53dc46f14f536f6033906697d3068c5f441b980d206e26dccbed0bb22fca6dbc25512a136ce1df90390779355e6ab8f2f1e860cf47994d5793fe355c7d8491584d6245248ec25b123936be0e291b49b5710e41fd4da790ca2bb26d0cac707d22b5a14dcb7b07d22e42029c29b00a524fe213893e937f17642ef89be867305f419c4bb58c82190c31e8bb49b3b190432189fc9b33012c25642f585ea17126c8c4c11dc5363e2618fcc9b17130c7f24d879abe360e77484c11de135fe77084c11db935e630986050b4917d610285f49aeb061c10e4d71803e00440764ba98bb22ea26afc4cf09863fda4f2cb351abe27926b7d0a50a4d0ce62b5833894e7409478c8a729487188c3108a429a7f0c541898f0a895334fc4f343c38ea212a43f9869b078535b63128621196d33e667c8aa30bb632ca67cc5e10ba62a924dec6230c4226f2097ccf9216e04bc09c8ed69ad311b414083c1077e09ec47c4d6584f6359206dc0db004d2c8e2408bce814b1a64052433986fe0ce225ac6630969259e31286270c462c8a0e5c1cb04b6099455f496392ce0d9c4b14b278c4a189c3108b268397072c59a4d6584fa0b8232ed003099e3bb210fc21f0cba2c2210fc25b04ca2b320e5c24f15c103c60e580f10396298c12f8ac8839709ac10f40f184aa072a009c01301e1358634b84a891970104465809a9403280459a40538316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c25d85ad000a33ec33287711a550016832803b19ee234c101820502ae34ac0ce872b0ae21cf424e84a30dde00148bf40678d52019c83d8cfb0ae20814884405180b6021400b80398a66348c36087990a6a1c441ab8cf28057016c04280170f321e5c247869f21ca348c01585331a2500ae02d82cd0882113c015403180b60b4404280171a360b34220844f0982131c2658d0f1a26345c015c02b2149005e02d82cd05a20214220844f002e08d426684c91be242947518e8f0057165c2cc83c10359005e26786d10072016c0188e010d860af415d82b70f321e5c34f848f21ca133c02e88c52262005c72885331c823cb46a081f900f9005e26786a9117a42f406385ad118a44c400b84cf118a44c409b81f90105005e02e8017005600b403f81a30266020c0eb81d100a2055c7968dac80ff01fc6b186651a6901fe08386651e5a3a7a00bc08100fe075c0f981e7022604ac08f8051002e041e7968dd6802f005c0e8810b02ae359a028cd31212634d201cc05b00621e643cb869f091e439402882cd1c7239ac2998e611e5a1f0c6a28d431cd100c6267805d00b60b3408c80391c723974736815b052a0a3c0838031117e231483291310cda01fc27981130256047c6a291031af900e608c84cf0d521e4401c8031033e082c675873f03e607fa105c67d0062056c1dd88dd033e00c426786a90f2207cc67181ff820e22fc45e9065217a078433680c70c5215742c584e70c8a194a0adc69d0f2e1d2c2b8810720be078201cc1191d0a00e40eb81ff03e6079c73b8da91ba6166c83e403982323a1426786a900ba056c01c80c682b721d443987d7118a02041819151005a352473f8da9077606c201cc5ad02323a1402d84cf00ba056c6e982031d0e218473b820b1a921b444629131010200b46d483bb0071082e26784b90605080e3cb86c307ea1d920adc5b10cca39dc3b58e868233133c354805b059a046471e82c9118a44c42d581f91cb9046602d82cd099e017401891a3118a44c43ac807f03f204cc71c405b810a056c02d8d03023220c470f41199c02021402d8d03100e38640ad84cf0416389408c8e230a6638c435f8e3504de218208cc05b100e056c70c80851a06082c71284cf1c021a8c156802b005a34f46cf851b023238cc45a88bd217a031c4308f210b5a38d46e483ef0406073a156c05b1c320214681813300b6201c0ad8e19010a340c1058e25099e017470087af00fe38d489886bf118a1eec718420b8d3e082c71188e707c234f46a18e2c84171e14719867b099e017470080510a661cbc09b8e31117a231435f90bd226238d4332807f0106372401681d71b3e0ecc2cc910880b7056c403808500b610941568d0f0416131c0d68d128417016c042820b117a043c4038d0700d2182c6918325066e0b6c35f8d2b217a45841dac78b1a2d0ab602d8085100e341c0ad820b117a043c7ca8cf300d2182c6918325066e0b6c35f8d2b227a33ec0388429217a22fc832867d098245844258d1702ae1e1467b82ad1a4d0b6e3cc8710855b130401d420b82b61b4402d80850416343c403815b0d561b2c33c867b1a3e349c1f087851a26137468b420b908a056a02dc15b00b6043c45e84cf0559078633e84db22f5016e0ad84cf00b506b630b816180a2114c220881e80b7056c4038161035a016c46d41ad8062082a0b0c80702b606b40f082db118a44c41da805b80b6201c0ad81ad03c223148988ddd117a42f43058f950d5646741e48161066e36046a480a709c644f46e980711baa3cac2d6811322f201fc0168da889c73a0c3cc8e031d0d0ed601887cc85b737b439841e18d56016c71e80310cfa082c72a86cf0cfa22fc4629065226245ec01d87590ae2368c0eb804d076606740ab81e11b99082e33e8797076a1a743a585710946417c39841ad82b6201c0d6820b2346395425c869f0f2e0ed43a5859f0b2e368c2718e4484173804355805b233a0f2445e88c5217a44c428b8e510d7e396489e88611b9a391410586cd1af614d437582db1c811b3685e8dd50b5a01c41b991790226368c0f680828a2f145c2998e408a2f2314898805b0a2e3cb40948d408a2f01fc01582db9e5a35020d6c05b02b61aac403860b05b6145c74b8137035a0ed41d98ed11b7619ec01686cd22ca37620d6c05b0c163e546c986ab233a12e46ee80831aba06c476087b1117a42f46ea81ad1bce01c402d81b1014e3b0484687b102ae23146dd9131005a01fa28bc15b0da2056c40386ab00b646747ca82db1c021afc0b083370972228c89e83c9117a42f46ea87cf0b5a056c40388a50a2e1e2c6fa48a58f16376a451c05b1bba0f246ca8e9f1ac604dc03f8083005a075c6e083b30362002c3d888bd217a37542d681ad1bd601c484942db80b6182c15688c52262377416d880708a6110438b8f2d0662109430b47cf9baa16b43558f2109c621846f58dc11b2a01c48bc42db8d3e239c6ae42ad8da2056e40382db1c52021468d8453088210941568ddf02b61f3c73d80510c2e1324747881f9e5a1f0c19847cf9a36136444f415b884a0b6c0428d1b1c9204cc3e78e7b006222940ad8ebd0ef23a8a3e7c05b1c92380430b8305114a3af435f82a11d690ab6403841f084a0b6c0428d1b11460ab23e6c1331bb10ab668d8e7b006238a47248df10d6e22b41568d8d05ee) (ReplayFast.packedGroup 6 0x2947fc83171785053e79b82730cb63dd47fe85cb0486053a0cfc3051e6e02847e5848b033e3dd41218b34833f122c021806f0136075c3df8f53033600cc06287e10fba423c419841508260dbc1c583c9066e0b0a0ccc0a100860cec7ca88e51036090c86b8f75042209cc7fc8fe3201a122c2ca40959f960b647f182cf1f6a044c11a84c71fe604fc04a8f3682df017401786b082c335944b8415b858a35fa0a7c5bb167904ae2f885a68253153410f411f823e13142638398823f047c1218f3f09963cf208fcf7d09963dea08ec1cb078904660ed8198822f00f4251410b89121d2485241078a663ad2080c5331ca1031e3409065117e454204fc38f0b9902163608710810301bc83783eb027e2854431407f98022fec39d8bda805714e44284017809a2f9a002c2350056020470086bb0d7a0014244838b214a005c3078449089e185403f8a7f031e1f9c1fc85c5010a34ac2668eac810b021468b8d0b1a0616bc0fe83d3153502162668e631c4a07e446c4081802e00ac3c3811680ff1104303844f0c2a1d2408085a4805700ac00b80051be2346c30d84890ea2429426684c9060a0e2c27985710e6e3a3c79685991aaa36d440e8129045a07b406580030fd61f8203ac4cf0982343a02dc9c704a2275451b825313f100ee26384cf1a2500ae00b84c7099e130468781071a25005e002802b0912010c40b801700d601b403780310076050404e805b0232374a02dc44908a60d6c26084bf1c9236347148ea30676084c02d40319c4200c2015c017005601d4710801d0f321e5c13d80310d2601f636a867480eb00ac0028441089e186c3a890a500fe02740c780751c8213147228213010901d600b806f00561254002861b1c021d4403f809d00fa4294035806d010201d203ece23098a389410980c680eb0274224845306b6113c6b58d85098a131c6c4807504261dd42f686b907ee01f2040c005002e00ac30d8e010ea201fc04e8495089201ac037806d089e14d46eb853d1d2e1ae403a809f010101fe2298441112900ae00b806b00da01bc0028453088200ac04e814100fe130408581190c3605bc19841198892114c1ad8e1f1b0208bc71e4107800a041a085c0051ba6041e0b0861a80ff005c035806f00da00ac002809d02821124229835b003a1e643cb84410c1e185413d81071bbe373408e8693066219d40b786bb0d72374c2e784bf00fe1e346ed41078f321e5c13d81071c5235dc34986750d7214f471841078892114c1ad87990f2e183c227861504f6041c6c68d7b0d2619d435d86b90802173c6ca84fd1b25041e3cc879704f6090c083833b0692392472886931275041e224845306b60014598409f88060f441fb8a0501f22cca015c01703ae0e2c036806f0056132c26080810806031c1658441089e376c04f8dd2818f11042278e251c3e027e10780848103110422780810426083c72e8085a2860f02040c6070c2a35440ee90a5013e06ba015c017010e1124035860f00da01bc00284530c2a0d6c01580750d761ae42e7842700fe394429e8d7a80ff1124227840100fa379c29e8d6a80fb01fc6bb8d7d00fa365203fc07f1c3638d471885bb07aa0d04627407f8a7a39ac769807d8b762fa203ac44908a60d6c6c68e491bbe090c6a9405b9bbe38a4224844f04ea3992015c44908a6005c035806f06b6021c00e80050f321e5c13d86750d260a744368e48802f010c00284530882026c015848f0cd20a8c152805b0f6a0cc400b8d510e423a8c033c4bf1cf5005e04d8441089e1df400b405b8882113c0288e21002e1e04018ce7b097a3a3a015c0050086026404d84530c3211042278031006e019c02d802b0911019e30c8453000a010c04c8031006e007c04d8441089e09ec02888d70426019c7ef89e1053d019e0028043013618642298099006200dc028821311ae44bc71081130f321e5c2208449089e09ec0578103007629cc4cc8a1d13ba0c1433a8067097a1104303901f1a92387c71e8da91cba374c116848b07a22c02033ce8f1c82388c70786b905423a5a01bc7b5027e02ba018c0050086026c04c879908a618643cb84410c1e1124303844f0c2a09ec013814f0062016c3da813f0076232c0ae8207037a28744ee8a15066219d467a816f1aa2019c7518e45093e39dc6c48e250d7227fc01b80a104ee2bc2033c4bf1a92360470f8e3d1b5200cc050827706762bc202dc0050086026c303861500a2122415590a480a3014425f84bd1d15014673984c51ced00ee002845308820a7c1528699066100c689788d702b900ae8a1801791ae084c1e0400580b60b3404287990f2e183c30a80171a16341c0028d170056343c247869f1c02439415b86c31a4634ac2e285af091601f2015c085002e016c1688d1b0d52001468b82cd1a160cd467b804d00a2344c01886d1117a42f47908cfb00ea09ec3918d1f1a2e346c3548d070da222f485e8f2119f60cd467b81571a2619f438e8d230a7a16046798cef014e00ec01340058062016c1688085002e346c354802b1a1e19f48a6827b000a021402d82cd002e00c4033407d997e1c2c62b40679a0e342c3cc879700ce19d415b848b21ca348c628870b194d019e6838d0b0077122c4cf400580b60b4404280171a3600ac687867d00621aa434c869d05320a5c68f8d271bfa22fc832803b19ee)) (q (ReplayFast.packedGroup 6 0x10fc54f802713ae2b6a122c44b087a0ef20f4c31303d1082e0f9886915e609345aa40db802a034406d41ff802a035c7ce4115802a091401380cd032d00a600a811500510046008912680af087c5d18057164107ce0f9824f04b62bb20f9cac104ca2d2a0d7c1af1582097c52d41af849e09545284119830e3fc2019c4190bd100560d7801504b600cc4ad82bd05ae08d2019c015035e096c08c81f312b20af4019820b137a18f42e9829f03fe195c15188ab09aa23ac32f894a83ff04640ff8032802b267c00a85d105ee0af42f881af0232254410589a10a9a0ab44d64303912221e20f9c1f3057900ae32387950aba188432b88a911ee1ea43d2843100550bde01981ae84ef23dc2b641ff8a8207fc13b42bd857a06ba16fc0dd06550b7618c83131fa90b6e0028001062a3902164c453059105b6315855d02da34da16cc09318710b5e2f7801485a319f401e85be859b23cc2e888ae8597348480d41ff8922123c0ff42a3853e189432b88ab11d60a8c4a490b504b6262a164c00506590b1603a8df0852f23ac3cd4033852e00ca0ffc63903fd0b0e20f9068857b0af421a891e857b09ac6db421188de0842156c6230c86096c32b90b5134622ac4c588eb09aa197c4cd42a39342096c4ab429f92c2096c4d6429d899e3b9a14cc0b10dbd0a5e136825b120d09ee2bb885084ef15142a489b284eb17ac2d0426f8e9217c441b422f81ba0522108c0dd20a107ce0c485f103e506de0db8d8b1dc9082e248848f0c72155c0ffc0df0a4906ee376852a835f06bc49581bb12bd07d631c80df048107ce24784931a01079e31c9032835f06bc4dd85ef0966270a0dbc4cf1b2106be00a89ba8337117c423419988ca413c32f41658c7e05662a290b482a322ac43b8f7e824f19045b74095a152195a019c90f04b22542011c2dd0549007627385470f8d005600a8023091e26ac2ec85df0bca26944d1891f0de6046200ac023098a059400a8095091e1e246e8848b1f91005601184cb02ca06bc00e8015091e00cc04c87250332054409340338046132c0b2848f00661c940a8c48b1f9900ce0d78141027e044c01184cb02ca123c019809302a205641698fcd1e723c1c7db80a10d6e2394129825b125505460a0813f091e049c7808f351f8a0b7416b877b1b963ecc7f486b705ee40b47c24033804600cc39281268067005400e81af0136075c0a0813f0226008c26581650cd2123c0ac82731f3e3f3479c8f071eee3d5403180a10b62090c0a8822d096e00cc0db8f990fde0a8c3ee8eda833306bc00e80150852025a0b2c4bf004505660d782df035e00747cf801504e6008c24787830eee169c2e581e6824f123c25f84cb1fc9025624784cb098a3fd2011c48f004607d4370809480470254370802302b23d0438e812682b3008c24784c11e6e14f438e8ffa824f14f48084023803a06bc09f80228243122c189837507cd03165499099081d025600a801d035e026408980c502b202543348671024212f4002848f02ca066409389d31f75066604a81590e3607ca0b2c015003a06bc04c8113013603140ac80950cd20a942138121097a0a8c1828069054205947f5871b1fd905960ac8015003a06bc04c81130cd2025403480c505460c1415082a50136075c09084bd071610441e9876f20161c6c80a41218cd200541518671060a001400e848f1cea274c7da806905421c647fd4095818a005400e81af0132123c09080951fed04860d78015003a026424781f5027e1ed406280050cd219c409089d302b2026c15182a509aa044c2608fbd1e1a1adc7a080a1125e2394116839904023d620acc48f0332005400e81af0132123c0ac813f0e363ccc29e8fda818b123c062816503333f5c2608fca82cb0314247816502b2005400e81af0132123c3da87210aae0cbc77f8fcb03fe3f620b2c0c5003a06bc0b287b50e42352a0b2c48f02b33f4c25e8fca818b066438f8015003a06bc04d81d70132044c338848f03ea1ed409f8159098216e47cb8f37006a028418983e71016203c08787df1f2a03147da819b10ce0b1c10083c9066e054c7ba41598ce200742478ff71f523c347a0803d01420c4c0ac8519101e3ef43ef90d7058e031419b81651289066600e81af091e06640fa87b5065e2594247820b098216e418b8ff884173ea418a900e83331c640cc420386263c3a0ffc505132507d60fa8ff30982400a0fac4c7097a3fda0ccc015003a06bc04c81990e4e15043da8557065e25e44b2897f0c7e42d44c04199920a005400e81af0132044c24781f30ef61e243b7897f03fe07d47cb8ff903323fcc342831506e215348cd88c9106507d635784bd000240148048feb201600f434586e315261cac0fa41ffa00e12f47fd41f3802a00740d7809b013219c409f84b312f636bc4c1886706be25a44ff870b1e8506be24781af03e61c940fcc4cd1abd07ce0d7872503e6123c0edc4bf09963baa0d7c1af03b507ce2478d8283cf26fc4e185d51381076e24781db1dd212f477641db8992123c2618ff283a30c4c28c41af899a123c25f84c51dcd06b63198f830a75000e11681ef0005067e390832e81d3122c0744199866e0d0419e8f3715d23ed20a7c06f1f3d029608790bd1522467204ac6a90226010c04a8235098e3fcc0a0813f1e0a3f2c79b81991f6a053c7f1848b033e) (ReplayFast.packedGroup 6 0x38241cd8db500820e2c04b80550276097c6c6811502ae377c0f1824314c50156724848b000a382422984410c0e3554195823f0626446c54181e31bbd00d601a8e7b00aa08d201ac0051cca110422780691b6600d2034c0051c120e741cd8eb9207236d202ac0051c1239947248441089e12fc751848b0efa0efc75c839d17b100be0028e091cca110422782eb005e0efc75c839d17b60b1401ace49000a382404f8bbf062a0c4c02a402f800a0bac7328e492386346c266877d1d45001e3c48007006a00bc68d8e4900f201ac09f806904263a8c11a84bf1cf610a47c84069827e01ac0028e09013a097c04b82d31aaa003c0228e29062639ec35b8069055d01e6724802f1a36001470484530882181c6c6807902823554195823f062601ec0028e09040e08346ef84b71b6901e672480791b1a00bc68d860f0c2a020410382131bbe0c8c75140819c9201e46c6802f1a36001470484530882112404e82d31c520d6c19d808100da097c6aa832b016d02066c683ed1bbd01e60918d8c805f39243b98ebd113e0014704802f02661eba02acd55006f20d4758403580aa133c01b8035000a1e2402a807905ca001c38e845308920d745e88bed08820d9c5e28723059101ee0d78d2515e5015601a803700aa1dfc3c580b501021aa400286190c1e181c30a84cb1c0a389436588bf117a420408783e7064a37d424f833700d613a2030c0051c0a0c546fc8d5080ab00d401b80070f121aa430786150efe1dcc3c580b50b8a018445e810f217a01546958e351d5a3e54192886b1e42365419b83c91bd604fc03d40558c2a183c2e280cb0c2a183c2e28061117e22f484090bd021e199402a8e251bea376c09f820706e5015600285af22c22ff46ea8055085237bc12f83e71a79032e00282e51a2e16bc5fe4037800e00dc11a84cf0103132c1da4037806e08d43c58d50806f0054169814f00de09f422986190892113c30a80451f22020401b8ef6806b1e2c7038234800f08d43c480071c92001c01a40c99912216201ace4109ba00d205ac0050cfe19ec70940618e621b3c3538e348073137411a40358f163912016ce49098e3902003c7890c0e1854030802d008a00e441a8ccf0eae13cc38a8235000e0b4c037814f0136084c3bf85a4800f186430786070c2a001c6aa8d4d09ba058a003c005016a001c0008e0909ba0b5a003c0350626032c7478e2902620cf41508371000e032441940cb862600d41f3880f0fbe07a4711805d02621664065822d1b3d02d60028eb51c2238c433f83e70d564072052cd55098e353201cc2350f120184016809f08a61124052806f00d6041c1ad8039023e0cec09b8535016904de50780f91689047e09a8d8c807300e4307806d013e1854044878b023e171c15140a58f120184052802c826b131c6c241079c52131c71140a5820e029208fc0b5062a13147534107802a181c0228429012e110408385c303ca08fc06684ad095619ac83641078c0e1104075d01f0b85029602286190c0e113c30a82731f3e026c04c815d0426020c29480db0276047c4a140838c0e1854369405d9c4613747124039800a382400280eb000100b6030809f0f120014016805d007200047048cff09c22f1439382e50a6a04e46b94039800a020c01d8bc505ca1b4445f9081114200bc01c8d1281073a3c7588d1b026e1a14264816e80bb00b404f87990d2e20d437f871500ba041c747405d802a017400287970076263461b8bc50dea0b9435182b71e92303c45f870b21020f9c6ae405d800a020a016c005005a20d438a805d010700042998e1080bb0c4c6aa8d4d02d633ba016c005016a031c09b802d1c1a07dc758402d802a031c09b80650096001418a8e0909c219e439786a900ba04d445e88c50a6600b489882ad0a6a366c0418d73014e04e41728def12ea02941c48dc482731e6436083570e21031e0028cff062a347a05ac2db1d25019600280b500ca383205ac3150626356204fc00508a611041958835059101863c480611cf613e4747406180c200143cc80b5000239cc01e87151d2e1a94145813905a213cc37f86951d36027c063428b800a0004739803d060a228484088bf1c4245f2063c78b1d1502d603080b5018d058e3c5849e818f1c542998e8280c31e2400280c700c21dfc35040619cf604e400a8e7b000a37ec73f83150d0a39cc30386190a46114c220832d0f321e5c618898d178a140c39386751bc23524872912d1c3e01846c041398f160a9a063c6070c32148c3c4800502721a0c3bf86a1057a058c063800105b600f47ad40c782c60014269828b1c26031c16bc78b1c09058e002845308820cb47048e8f062a13fc0b142bd802a181c30c8523000a114c220832d0f321e5c3518675057a3824747831509fe264215ec27d0d4e1aac15e8e2309fe26c215ec4d3054e1de474f428b8d0600f418a908482733a4c75884d30efe005475880050f321e5c3508ec502721a8c355867504fa38b209cc0051c1a00f404f878b1d4d019618b8d3880170af4145806507b63a7c0058ed302720c54150428b9bce0a2c6f142bd979a2f0419e82ac8203040472042ad800a384418a8ec085472f142598bc885170cf418a8bbc822f00f48329081022e1cec145429f8cfe1b2a0f4c33d025a07a212fc141131d08a600a848705f20df43f8891b0452))) (q (q (ReplayFast.packedGroup 6 0xdc56e8bdf04ca00d201dc599040a3c72009c005089e11041df801317ae2ccc5f5803b006e093c2cc87f303ca2b7a009c1690026386a02ac4cf1a5500ee5f58b3304b22812018c0051cde38541ce8ed4805b00ec363803122860114083800508a61124171802d013e015404d806b026a0d6c19d8a01179e094c53a4055800a113c22083bf0c0e083c80f803703962f7a001c003046900d6267800519fe342c67b81ef2111000e002844f0882001c010877d077e1dc402a806f00161b1c30786070c2a000c01b820f00f200c412f86b48007015403080070016008401a86c700620114016800300ce1c9a001c6c700621df405a8771000a1c54667883500ba15c42cc80a50d9622fc3f4908107ce37dc0018d9a80cf1e64042403580421df4002844f0882001c1df806f0e4600142298441065a181c033823f0069019e0a08e2680ab0184003800b00421b1c0028441089e0bac01d82c5013e1df41df807d013e00dc02a85990fe6155c43640618016018403d80670e3a00ec11a40698aba18ac69b4067801600843b8805d000e11043be80b5000a113c1df86cb117e419403f807517b630045f6805500d2019c39d81e1022e33fa03fc00b0d8e001c2248441000a113c010877d077e1dc42298607013e01f401b8599009e1fcc8d88ccf0cc61c9c443851b07f608fc2fa407d80421744005844117b62f845f18bd917be2efc2638641216a09b41328bdd1406079456e407b802a11240038061000a113c010877d001609f4363879908a61e5c30a806f11ae01ec1b0807d112e01140ae91b7013101f6220860700de008446b901f000e00dc002844f077e002c363807d0e4600c463f8c7104ca2bf203ec4410c0e008446b901f00161b1c0028453065a1c9c3da8035806a07cc60e407b802a1df43b890e50d8225cc1fd88970e2a1a8203cc599213617cc0ab85ce80c3001c0058021056a0adc030845308920d8403c86c7000a0bac220860700f6083c4da813b0d6901ee0038441000a113c010877d077e00dc00a800b00421e5c3cc827d0cea174436387270d2e1bd465080311902320c63f8c79182e19040ac40798d8e001417584410c0e04fc7134061802a1e5c3cc827d056e19d415a871500161b1c003800505d600843be84410c0e1a840228061095601e410790171c2d01e6220809700cb07942e140618882181c2f8859901d5017635386a51da500be13b88e8804308d4003800b005e017439a80050cf6132c70280210d52407426386c70e6e0014702828700c2391202ec1dd09963aac6a88015000a381433f827d0f321e5c34d90390cea36c4351902e805f002c0178235099e132c68b405187a22f5a017c007000a002c36382e3046a00bc3df806d00ba0194028848b1be638648228da280cb00142278441077a11245f28bd907f21d9c01b405d8882181c80f8007001601740e58bf480bb0f242208607203e001422783bd00a2101456e82651a0901467318e3909ba135c0338e61008a3e442ab8082805f112400286c705c6113c1fb802503ba00bc245805100ba0f446ed84dd1bad014600284530882112438e872306ba0cb44368bc3028200d2017ce1907a23732012cbe51666096c5f540219cc60e74755401387aa3722005c02f00161e1c3cb800700261dec002879908a61104303861500a20194348868d0b420cb40108e451caa01546838e3d0afa136463d40218c2a181c2d0800500f200840128e051c2637ec26c807e8043185430385a11cda008403f402580f60c547538e7f1d8a1364012407b978a2efc1ce8e8509b23aaa03cc0051a1633fc06382851a4d01963cb879900a21dbc009800508a61104224844f0e32019413e827f07f21c7c196807912c6058203cc96d1c71019600a87970f3201f2028c0151aca1b5a010ce631cba13646854013800a11042278012801700bc00380050882113c00580138ef60efa005c007005e002c3c3806d0ef61104303861500261a44022858323621694100809703ca446a009c01508821e5c03280050f32114c30c86070e3e1c9436d86e10daa0cb429180510f7e19d401a901f0042004a034c48b1cd9019e2458e5c8017001c3c3876f001501963c3838b0ef600dc02084410c0e18543b7806500da08040ab911b012e06740f285830b4101961c5800a80ab001471c8df3073a3952005c0150c2a183c2e4844f08920fec22080050f32114c3cb87190e3e1c9436d86e10daa221c19689730cea0edc010811101460404227844907f6002c4b68e1a806f001401b8df71c260e7c6cd405180a2305a01bd0cd073a0e846d24035800a01946f98d4106323932017c007005e00d403480371b6a00142278441077a39247328607203e122c0f78afb151e024c511824b16d900de034802f000a00d41718e091cca3924020848b006e083c04982351d46015403383151d6220d473d84d10e463a3a033ce490916015403c809f00cd01e63038a13182a048c81e91111b19015672480051c12114c2208d5506560c4c0968a12806f3924732848b0882010403780051c12114c303803700aa097c6aa832b047e0c4c5768a8304922d2a02ac031046900de7248e65091611040028e09089e027c81c83bf182a015418a803680d300147048e65005e00d458f82e300de0e6c6da80691cf608d403c820f1c3901e6724848b000a) (ReplayFast.packedGroup 6 0xcb63a886110659136e17e86e480a3014410e44d986621c9c17e8e0289af0bec0574045808a01042d142a1838e0a82024c049066101ce039806b05d1089e113907e89a701b403785cb0f0e1b12268c6030b89133e198869906550f2e17d83ca8987173c3b885c689831b7461e44bb89ce188c07990570a0d12e637084291879008e0118166851b11ac14644ab8a9227c2251d0a5065d127e1c28bf8893b07240e38012892728cc51c865f1445123e24786f28923180c290448f9dea24821d7c005075d0a7643784c105391226391832e88af15a4399444981c60a441974033838a00ca21fc423051e022c86943f183860fc21dfc0d3077d10d66578ca90cbe31ca218c6210c462e7a217c73b173d0fd61fa8e0a8857158c31a81e087eb0fd44e343f789ce40dc28343f5885611bc1fb825b14761fdc518823d14660f8451c8a230a8a0fd2215c46f07ee08f44fa87f713e636741f089fb13d6105632f841391e6104643e8235081f15340d043f784b209b43fb8b870aa211bc11e8b89171e0f845b68b9107eb19041f9c36f05790fc60df8012871f120407f838e87df06fc0bd821887c306441f043eb8c7e0faa1f6ca3114720fae2a282bc87c3061c19c901301a6004c0e183db8bde02d21e9c483071d0f4639d815f06f210143f643cb81a602bc30282d68273101c09c411988de04621e2c8b311790c6e18d8c88877f038c00943bb8706004a1dbc48712a90ed615a808b18710eb63708429166d0e9e1d383ad072a095c5d843ad875a0e9a1d9c46f19f90eb61368394874f0e5465d825917150e863de889c873f1e5c850439d8c561cec63e40e78dfa039c306421391d61e4c66490c10bee084a1cdc7070d661e9207dc0fb110615b21b2c70b06c90e663788865075a1b7a1caca49146a096c4fb438f8e16151442a438d80ba0d821c4c28f202d0dd6049814681230244412808b00250dce0e080e581aa03940094371830e0ce480981ff0386021c10b436f8bbe08d21b2c2ef05910d760e2876320d10d06432836719d10cf62378238866b06f40e081fe864b00ec44c432382be079a181c5090606162218ccf8310c90c560288013094e168a17bcfa70a110b9e0af821c85270a4c36e82ea85cb121c82d42e196f628a412c8c8e84ef34fc13b42df82f607fa094c12904690b7617f80ae85af11bc11f42d186f24002156c44306c906d616781b48247048c156428182460a0200ac123002908a6091822883ff048c0ff41158246045206dc12301b50276091809c812f048c04b408582460212041c12301050206091808080ff048c03f407b824601ea03cc12300f1019e091806680c3048c030405d8246017202ac12300a901460918050807b048c01e403b824600ea01bc123006d00d609180348043048c01040138246004a164c483204d048e16b812305920b444ae82c9123a094c49442db88da079216bc9711286096c4be42d1923a2452164c94f123a26a2162c46710ca1bc444242bd8c4a233c32f42b791de23d441e87cb085d0abe02685a6855b18dc01d89c885571b84153c2e900860b8a151c3f307e2115a150c38320550a2e3ae838507f50a1e31784e70bfd0a16378850a836b010c0da4281844e00dc21f427f8912149a13ec1bd043109de16e8efc84e7155c4b7408188360202131c4d514f5097e2038b1884970014389412d884204b20a7c2d3029d08b632788b680fb111403e40078d26001a109c4610729083e1a483ca80ff038c03f420588f62462030c48700c10206243808083ef191c27541e988560e3203dc41b00f507862f882aa83bf098c67641dd884e25aa03ec45300f906e61c28732835f0be4424418d927e186c137416f88ee2c8a0b5c383037a443a0b4c0e11265058e0178cc882c311bc16f415d880a0de41d34159827a0cba09cc37917a504de3128946826b19043d541338e1603fc3d641238852048a052c4290149029e05390c2826312cc11a412d838a237a091c6e1163d047e048829105c1046e1378751127d045e1678972821f0df420c83c0820f1e4c315884c820314242fe858881d70d9c86140cb8c52125c28740c79bfe2142062c02f0cbd0076111801c816f0e5463e40b5884e0862053c27710ad0296049821c802b029c02380150711028e00a8d68813f0054140409d802a34a204bc0151195021600a88f8810700543ad4081802a1d0a03fc015122501f600a88a680f700544a04079802a140203ac01503bd019e00a8ca080c30054408405d802a1f4a02ac0151019014600a818c807b005437a403b802a41b201bc0151fbd00d600a8b94806300543d9402d802a046a013c01521dd008e00a90e48043005433a4013802a009a005c41b2139001e02180228007002c01082350ee21df400981b9002608d400580070042000c016803500ea1104303803b0062083c476809c80631d34227844907f2001422083bf0c0e407c01b803117be099456e403b8982397201ac6c7000a0b8a018c005089e11041df86070c2a16a401b80311b36367c6df8da9007a0f4c0624031800a07bc8448def1bf6384c1e985848027001c00580030d8e00141718035000a113c2208007077e00840018449112e0fdc00987711bd639bc71a803100a100d6002844f0882001c1df80210016000c11a86c70892181c173877107f20154009803b203e)) (q (ReplayFast.packedGroup 6 0x5fc76645359642150c58d44a781b6129a294cbdf06f22faa291c0932069143e21083d68a0b134401044a78a4e14a425384ef00251406049821689eb102424c44eb81261b8437c44e385f2138c13143ab88460eaa271c46f0766037411c83c502f615820c2c18504750eae1d5817d09f51386067803707e2021c10d449988f2216a21fc421066a086a20ec379080a33921ebc1c50bde086a1eac5f1219e062419a8218823f0acc4128501083a047a1e6c0870025047e0828103023e004a1d5c2f907550f160498142831705f40c58012875710fc27543a38bda224a1d0cc2b01862c3a1bdc54304690bce37882ca85e31c2c27042ed85de0d9c520429f8de20a7c43242e585de0d9c122c64f04890b764cb8864853f20e447842918c8a429a122c70b0a45058e1eb822c81fb13d442940cb8a0a032c55a8abb0c5e2a9c2e1846f01ba233411c8ab702be058c2458245153a0b4407e4245957a2a9c0b1848b0196170c06e846f0472057c4668ab714da2aec22f8ab50c5e249c1528a8d1502091417687f3152a125c39d865f0fda23a447786e1083e0dec47b883d1fca406c1d587090e0a19fc1e2829e82c72af45408abb156a18bc06585c314da233455b80dd08de08e40af831100ea0a4454a82ed0fe6442439d865f092e23a44778f671fa223dc448877d0ece15fc2c684910b6a2ae207eca9500ea2a02065cabb156a2a24378862f154e117c3d088f110f623a447b8a6d08ee088c2e18793124e2af4165857f02c62a741f48ab901fa122c1b38a8d15021b8427182e5152a11b421285b709762adc2738703046e08e405885790196143c7a784990d9108de3028237010a040c16e42e591de20f4474879306f21da418384f507461cd439d815f1a5a2ada07ec6f10c5e2a9c22f87a111d223dc2bf8a9d0e9e0b2c356864f11ea1f2c478887b0ff211dc1118793124e123420283cd07aa2a543b4822d0b6e0bc41798ab709ce03f429b88511efe157c1d0416394da1bc4317845f0f4223a447b857f0e9a0b2c380816306ce2a34540841f05c9058e53686f10c5e117c3d088e911ee15fc3a682cb0e0223d43e58477091a100c0b18a8d05ca2a020b1c6f10c5e058a282c25113a9138e0828567056a14d2270c0ff0fb1134624382b3083e015460c44bb88da1f8c0c081f983fe08fa0edcd8703f2076a24dc26b082e1382120c0850481105e1358269032a095420b8b8b0bb618f424d85388943369c58844559582219456a441784aa105c4f780f104aa01d459a441784aa03c44f78195119a2db45c58b8902da2e3a122c0dd082e0a3c826824505f6021404482b91ec107a60f48c88859b1edc45442958a8a0252015c5450eaa00aa0cac195052a1414550422980f61154114429584d60654270427b88ba116c50841f1852a0baa0cac9c703e206542718a710c8229bc13d8a5b10ca23c443d86f10c46151485a8f7f097e299213dc64114c6188c2a280f104220c4437680830c0213441668cc8832b271c13d825b0c86088c0f884e301e22aac5418aa9090a219447488f720361c0424d886511e221ec477883d11d2119c37887950c4642d42508a9709ce3dfc42885731546065454783790ed2174431184e70dbe3dfc42880b1061a12542b9855b154618dc44c85a102be2f1a250c62309ce1b7c7bf8851016215cc5518899052f064c2b484a084f7096c321822303e2188c27180f115562aa42378211119a0c443ca86ed1546180424d808309a2174432b88ab04f60a5a257c70f0e8d07c60f889c6885b121c873434788de0be406e84ce83fb0be40b041f184d610b4257825516f603c431189b70936195c2e885e103fa07c45c485630c6e06544668b8f16da2d2c2738f1310ca1bc439a834711e110b612a80f109c62e3c5c889b70f2a22ac475862310ca2d2c23780dd20a21bb43d090bf085a11945b681951712151413dc8ab10ee22a431184e704f612ea257c26b095e0954311857d0bca2e122bec9b70936195a257c26b115623ac12a80f109c60a945a58865171d0a96243822508de0be406e821100f60584267839f0472019c02684af054915de0c985698306158608181050025151e24a8f7e8777040c08283ba8943121c1af8bff057e00ea1d7c4a1075e0582114c41b045114e65c790b5169514d638e835e8a671f041bd85608a4703fc16445218c8215b4480887d0cae146e2a482348a33177c15e451789061e5468e450ba21208e2284cbbb10ca2d620d8c1b10e4d0a4604782910912053226ec6c11211134e2a584dc87731d7c26942878f260a1a1d7c3b9075d13ee23584fa8233108c08c416d8bae05b2280c2f902e5083e3ca820e8057174c015407f865201fa114c46b0451138e271850104d6141612d8a668a0715142a48c9c89c7138c24dc49b04aa15145c345018a8a138a24dc54515410e8624d8499074113fe6488865183d0abe06c832f0ea20aba27ec6230c422aca271c4e304b609ac07889c714ce297431f8a6f14e215b447d890111d621f44328a5b119a29a427cc1a1046903ae22e80ea8683117c1a044eb806e4132271cd5b01e2271c271825516be2e1c5c7863f1722120c38587ab11f62404475887d10ca195c5a585e1119a2e22274c0410285025604a856c89c72a845458a63071e2aaa270c255170d13762a28a308087010c0208245130d) (q (ReplayFast.packedGroup 6 0x36a331c17d01da09bc3298611041608d42ef861903aa0ce42dc83770cb7155c06d45f58bea2e42329cacf04ca2e22323c42702fa184410580ed0ba217bc0ea8619090e16e41bb85570c37036c3b884e48c3308d43088615120221f42d84615853609946d046118c8226dc2fac26515ad16e65c7826515a9169638e854283ab16e45c540ed90fe3d8c2db817d071603b42ea80570b5607542e98b51175a22ec4fa41d582fa21fc7b185ab071603b402b85d50826190480980b1030e16dc236842703aa043c78d8735050608d42a986571156209c4478cc70b4916ae5c3826d13e516965a885ab171107562d684130c821842076c87f1ec6404c5428d71207a1804301818708da109c04089b9007e44b407682ff0bea174410c81d5118616922fac87f010205f420986411ec617d41d38611846a154c32b860b09fe183e13689e68beb21fc8098f63150a35c42138187010226e401f80ed05fe44b481e86010c0611b446185ef07b6169608b8a3f05ea110c1ad45538aa615344f94413972209b44fe4377843e04a485a417d84b609540be85f50b6e0ddc5418aa11552065467c816486ef05f42db85f504b60ddc209855f06e216946138ca9196e323416e8cb28b4b05f41bb841306e2157c80980b10bea096c32185a50c1e184427f85d30762195c2a28c8a8c230e64655460f983e0ec461445a599220ec465e4413a02602c42fa825b04b228e4518839914250dde2db85f504b609646628c2f147632c465c83710b4a32fa0bec25b049e0e2c2e1887f162609bc585817d0baa015c2e9852082fb096c127887f0b8609bc58584271626104c2ab80db02fa0ce458683b11602121c27281bd0ee2086206dc41706ee041406d8b9d0025104e12d824f0c86087c20984a0876306cc1d8453f88460df41598825135e14fc00981031029182e45488ab11ee23ac257886516fa2e841f48ba6895f2e0c5dd83e917650e360498087013e287208bc939095e01f402e838d06be110c08b83bc8103061c236822506fa121c040810e8abf10642af452d9956174c65440338ec600ca288c04b1de901c60388a1e83ab404c7b18d71150a07521d7c48705f208941d744ed80fa13b2215ca690ba629aa20bc2ff020613bc06880ae826b11e409a4081942e02020f8c08f03e10216042823886ef052c0a4808701b50c8604683cc858b005410d42898c82152404a41f38daa00f202bc5db0512015c1d381f3058a096c190826515a213548098bb30c162d4a190c41714d50b162ed828900ae07cc12d8ba083e70e9c5c58cab03e6088c2408427049e2c34236818709aa404c65e8c2901621e4c17784670de20b1434487350a2214b414183771e3d0b1647488f10ed220a41bb890d064107ce20b8aa480af0a242ed842b00ae096c0ca860f03e60fd41c481ca83e70654307887f04ca07cc56a82ef06ce0b1414190170239183e1b883f504da404c4fd89e70c1702c414f442b80ae10ac305824f071e2c4a305c259032a0dc41c78a3a885706544db8b8f172210ac1b8811b159218165c485758442188c2a284e70ada025447d88eb020e15d43ea40578c0a096c302819504da015c1b889f28c0b06545c385e906e2087a2f4c259146110ae1fa8d3b13dd0a26144842b04b6093c2fa8b0c88570a242ed824f04b617a42fa85cd16222abc2158b010b522c4c0f9846702c7088c2b688fb11fe2404417880102c50a26144860b171516e61328ad08513176c2f485f50b9a109c2f7842b155e16a40f982ef0c0a155c31f828904ca0d9c56b870b059203d4699811c85132e3c5c884670ada23ec475879f0e6a0a2408e45a98aae16e2144c6e105b216a4144878e8c1b2d442ef8b4c8c1709942fa8ad08c0b18943138ad48bff0524471814c8bfb189c3108ace8beb0b6c2f4c9c71ec621fa2f0c49b1549176e2ea8b5b04b631222eac5d5084e176c2f0825b049e096462e8af5143613547b183710abe30346298c5705ba31322f0c5db16be09b413289e91586111c26a8f6306e22d945a28b630b4a2d9a2afc37d08da061c8098335866a157a1b8c5ef06e1176e5b5825b18b5175e12a8b5e8bab1754545825b14b9175612a826b16bd173616d85c28b8f0b8c1538a2a8b7f147c39344ff915222ac47b88eb07d213fc64545bb8aae0384652827e8b73038437e8d6f02d116c62a486568b5f023c0a645ab88ba0d9c4e745a98aae34ca1e3c5d3052909be213826f127e17c481880930c350ec63aa83e907620f1a2d2c5d302c9167e31e829489d31d743a0427f8aae038437e827f02d1011e02384e88b372a7455e8755157115e666581e703ca05ec21d89af0af101462f680508b33155c06f81488b2f120407f856d0e1623fc480882f10020d442be85958902222a187c37908c22164187883b0749162631b89c90aee28bc09145858aae037c652458390261e3a18ac63506290c3e3c9885710b21da4475830e8b03155c5b0430b890a193c11187930f560b2c47d830b0f7113960de8b16816f11943c988eb016d06ee2728495037515f61548fc28af3004c0818a2e8ae715b45dc40c9819203aa109c21310b1017e038909700bd132e77784cb0cb907ee77981fb201d15a60db8234801f003c34341c1838206f401b4163890a1e54177870b01fe1ee40b183508abf08540498a1c8a87040c5ff45398706) (ReplayFast.packedGroup 6 0x125c2ef81eb0c32433c2f788ab116223ac3e5813705ce03ac5b5803516810b9e1738523168107ae2ef8299024e188c09481a3038a07ac30c42e7880610145998b8301260b9c1ab41eb806622a4455883f11d604dc5c1847306f210140f583dc86072ddc43286f111e223cc43d887d046a0b240258b72859315343118497081e17ec28341018c46153424b85df020222ac32b85fb0bf20c0a080c877111e040214cc12901a200cc093825b0b560a64025c1890de62264025848e85332e945b889cd173e2ce42f7842901260f5c10e83d116f909f60c48299113104d62398d8e824f09b409a83a704fa03440c4812904b6104c11e88990b5627ec254843b087202c4474829f11ee27a41f4812713da1d3421083f9056631aa13ec13502520e9c5da803304b627ac4fa85d313f60af42a98234826b0344094803304b604d40c48899016217c40b2827d07322dc45d08ba716fa0de42028ae50346140459c427d97762ecc5bb84af170623f41bc84050eaa210c1ef81eb86ee2d020b2c42107a904d6094803304b62ed40b281350469059645588eb02ca04de4328137085e2dc20b2c60b079210c45da8ba517762ecc5d685d3052a16e45b54135886215240d08ba90cad04a60948135028a2d2c12c8a12828b096c3074135826a03446658129006618fc0a28259144628e40b281eb01aa0b245198189046a10a42f8827c859308d415bc5490a3107ae12c8a390f26288c31c90cf02e208fc2498a3302be10ec21c88e911de1cec41e8069074e118411185ef03d60b8423e83790ed20ea4186830706de3bfa0a2c1350c7e0344665812900662db44f7854b171e05940a280d507e62e240c48235085217c410c83f102df12cc5c54145a19e0fcc5c44135825209b4019825b13d611740688ccb13f6059409a8d4f13d20434214814501aa05bc4fa81890be208d413ec21907e212cc1d3416f84b6197c47488f70ada104a0a2cccb0c7205c411f814502f610ec21c843d080a3e944f68f47002504d6312826d0c7e096c0b7827d13ea08f410f8235095604d447d890111d621f43cf86570e6a176449083a684fb05bc31c865f11d223dc09a821f203e05ec1da80e4843f10e4219413584b61c0409a841282df09b431f825b219e27d432f88f310fa12ac27c41658252281a0a2d0cf02e227d40af873b056e197a094c0d1094a051431f81e5087a079c0bd8ccb01be00cc0b78c15185a309c32f88e911e623dc43e816502521584606856d185d05be13e80d1094a05146b681e702be00cc10f858505922f640b7865506a212545f883578e76197c865858e86a3037c66581e702f6155c31c852509de004c043814c82df1e4c111814501a218fc0f28459087210ec2528bf1057a197c2e988e9179e05bc5f982ef03d61da41bc8be4859303442c2814517ed087e06881e5087a079c0bd8ccb01be158410f427d81a205142c28b34843f3e940e5c013010e050a0a2c14501a105962a084f8828b096c0f2843d03ce05ec66580df0aae161409480f50ac22cbc31f8b4305da2cc2094cfa5079a0512068c0d1049e04a410f8455041504a613e863f01a204a4019824f02ca2e4410580d1049e09f45af82ef10fe04a407a856d09061c2c47f82c9105e28041bb835082cb072c43f4155890a120462e40d190fe09f4589827d159212143ca80d11612188c3218223126e2bb409480f50a8a139c3ec8707162212840b283990de223a447880c101721fe4428887b045a05547bf84bf1b79034613e85fd0aae04a45708ca501a2196416c41cb8396155c1ab45fd84fa155c019812906ae2b822fac0930c5909f6132827c8a7306f429c45b9970613ac5a0427d90fe096c13e45b1846a15a62ec816484fb16c4566812901ea17d413e83d3158509f60198ac504fa072c04986e10852405c30b856884fb101413e84eb039516c643f825b0c2216c42fa41b1836232922d8c25b041604a407a82ed1586155c094803303960d5e16c8ca506ae06c2199c3330e4d04a643f81290b62082c2dc824f043e2c442fe83988b73087c564845581860e642dc412984b616c409482650c3a087c10584e708aa16e447886f110f617f4286461d8c4e188c56646198c7e22322fec0b1078a072a0d8d0170dc206c22d8c5571a66072a0eac5b103aa093c12d8b0c8b6316c4127825b16262c2c1d88b008b6317f430c45218842345424384e500250c5631a861d09de0c5227fc379080a2b920e9c5f1031218dc0e985a30e8a36621c6c5d9051109a622d826886ef0aa416c437186ce09a6202849880d3174c034417d8ba60af2019c0330c4e1884311817d06e20ddc2db82db071a09a412a89f4871b29a412c89d086ef05f42e14371893629542db8ab282fb00cc30f903d10fe09bc019861f207a2c9a019c033138e00cc0be83710936065452d8a670b8616dc215816514dd0dc601985cc859b17942ec8aa481db30bc27f8c28806703b4019901301ae0334166818708da1744213838d1ae90b36166803301da157c7b1817d06e208d45da860b0b610b3607680330abe3d8c2db817d16b22d245a88b4f0c820dc411a8b53059a103a019c17d01da0e2c019805706ee175429085f486ef174c137865284fb2dec1328ac68067082c076817d0c22109c13786470ca6198c1be8033135e07542dc85d306ee105c2ab818b04fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf413f909f0c260782004c009049e01a2004c00d00ae047c0c78b870a8a139c5c88795171e18fc034862704422e140048b890a320544080893116d900260068057023e063c08d8b6d170a2e1c2a28b8f172218fc03486270012195c2ec8b8b155e2dec23f80af11f61eac3d487010e9a01440d88b3480a31514273800d023e0be403480510e6a03cc24a8751065a06b421c86ed02b241aa079c5630be2168430083a280a317c403484690c4e00343ea88ef11e620f43e480f30e460142079c0b101b2033c0a081690465014617c8331065e10e4141906b0a860e94082813f08060142057c5f100d211a400682f90c4e1fd443b88eb0faa14ec39a86ed055e02bc24a87510cee03ca057c5f10256371c0af817f0466158405880af039500260068057023e063c08d8b6d0ae22e145c38069171e11a42738b910f2a253431f83370c4e08ac1108203115222ac47b885111d6049c3ea853b0e5a1ce4377889b0cc20024557816e801323dc5c8879516f618541bc847f10461da40048278823f1bf4070855702ba047c16c86e10b7e0dd202bc00d034211ac02b8895089607742d4405780ae18f42ea8069023609945c38b8f0c0a2e420d0c00d0b7601a4313800d031e18fc5c78b5f170e2e442b6829507a615d447d85d101ea2e2443b88eb0a761f545c281a10dda1cd425f80f30162050c19780930ea2272a0d0cb8516be2e441c68b8a831f0994034416982be0fc410b4069831e190c034800d02d211bc0f2907101ba00c40a6814301ea1504188861f09c6135411a81a1036e177c28c85db012a31da0dbccb918aa0f4c65441a1998a316c1e98cae831f08d4034800d02d241c426a8b8f16da0adc5c44069801a05a401880dd029a15040a180f504b611bc0f290710472057c27184d5046a01a45b88b7907a6176a034c18f0c7e01a428c8b9f07a62eba0c7cb6b174a0f4c5dd410b8dfa03842dd893d021505a60d0800d02d2024c1c483ad08520a4c37085bb095a259c0c78b1d15ee2c541c78aca831f076c0ad85d116260a2457a415b836e122c0ad4169834200340858abf04b62c4c57a838f1611042e37e8169054216a40708557067e427c085818f0be235e20d0c00d0342024c1c483ad09d610a414986e10b7612b40ea8b0704b62b2a0eac1db0ba217c42f781d483432b8412d8abe820315342ef81a1092e040445589d90af60bda0a8c54d0342125c0a8415d8dfa05a415080e1081901a65b28b6b0cbe1cec03488ef16ce20f4287815d16b90c0e1e28429014a17d406c815709c10b9e3158356856f18fc15b42d1832a1782164c635094d0b16243903e857b18ac168413588b604d2150c27f0b010a6633384d082ab11dc0aa427d89aa157a13bc4fd0195092e2ed8c4a84070c1400640578716015a0f5c1d7093504a682884d8824f192c1cd400184ee000200acca5002a34ca076c24b0b0503460688d47062e1ca2068cfab04063f62063c2c5043900d62f48b86801b003401a8b4b0c8600cc60a8129184a034461680c70096105461340c7806a00346148c2d169609645098643025230943118033182a034411a854d0bb2146432b8c2702ca03b201ac127006a003409480d1026e031c0f5814503121bcc44c84950162134c14241eb8252003401a8127026e1bc443288f110f623a43c98623006607ac111864304b2288c26983f707d907ae48b89ee818f00d40068127026e2194478887b0de2034401980c704fa051651982591711031e55883a710ca23bc44888e90f26188c2e9855d216a15444f78a2304461cec0634137971e096451c412781a204a4093804b001a04dc2f78033046a05145f84137806a04dc00681270bde00cc11a8bf7028b024c80b86e10c2e076a093c0d1006a00340938145156208d42a690b50ba217646598189014a36e20a2c035024e04de43288f310fa23c443d86f10541049e0068131197900d60068129170e17a4019800d02522e1c0688127006a2abc64540358096088c23e8c7306f217bc657879308c210d4474876905de314c5f785f5006a02940e182de824f00340948caf01a22e1c321803318e6049c6458165195214b428182bc824f003409480d100662e1c09381890be202945f74127995606cc639847d195e1e4c6ad8643044632a421a852d0aba23a447982bd109e1fe42988246801b096c0068145001a2d5c0938129169e188c0198b4701a208d42a6804b16a2183439d865f0a32125c47785f90a25049e0068b530c7a00345ab80d100662d1c0948b4f0c4608d42a685d90a32195c5a888a91156059447b88eb16920fa4284400d84b6049c14c800d026e17bc068803304da27ec25486f111d223c447988f5107e21ec43e87cb03d631ac2148219031227d4150c2c9046907ae2f7845d034607144f6847306f2101409a885d07ba27943a682a908521b841c9878e826f00cc13689ea801b096c01980d10252049c14c83030bde08d409b800d010e070c24782170436057c2148b3b0c46125c2ef8357168104de14c81270bde034409b80b101ae033416f81ff07e2085c81582a1012604ec221844b130a2d0414f8b30826f049c2f780d10532433c09b8bad10ca23a441f81eb05ce0d045b2803516750b9e201821b01262cea0f5c1a3038a2dfc2398379080a0f7415482d9167504de06890cf024e0a6431181290066) (ReplayFast.packedGroup 6 0x7407d81af0122283207dc01d020e015c0a280fb026f095c09b40fb8012121c112846f05f20e7c07d8d0c828b00242328793148a27e4526862f044619240a28a190de2219416588e911e21fe447b887b16de139c42882910ab616d4523822d0c6e06242f885370a8e168a0a2c00913f21924111862f0f26139c8388ce7148d04de0048b55122e2e8a087c465091a066c2fb830e820f00242598ca2812318e421083b5104a0acc37086f901ca0b8c2e380910c2e28bc056852a81f7304415984b900b903161598aee803b002400e8a2116d2002412b8c5880ff265c3cf4033801228dc522829f14310076004801d006603142368187084e015c07d90131ec602c4083825717460a7c59f8b550dc213ec03f828c820f00241708b8d0266330a07dc009138a27e45168a4d0c9206cc3aa87a911fa1f1411e8a4701e3249411a401d801200cc062846d030e1144087873500ae03c47b1801d04ae03de5d180fb177100760048033018a11442368187021e1cd402b80f1207a187c7b18b8d1986007465640f1801228dc5268a4708be18ac017879e818b002405b8c74806b002401a40b78012346451340958cbe291a019c009016e17c40c4809516d200cc4fc836b00ae41c45aa88bb17462ee41348b81084214e406290ce816f025402b800917562da432f88e911ee15ca04ac009012a00cc12b8a20812b025401980b700ad031610e821900da039205bc257001217c40c48465149a41c48678a1901620dc414f8a2d148a10840a240958066095c0048057148e28840628a4c80f7088c232879306f210dc46040338012015c5c68a3718b2088c32480f70902330c03d8c2b06d20bbc0788c8f084200cc8678cb50aba1cec18f8cad0c7205c411f815f087610e404a862b0e76223c05b810703761632019c00900ae2e3462c8a3701ee330c03d8c2b06d203c46478421026e00cc65a81890be2051629c8373043100ce00480d50c7202c462c8a3701ee330c03d8c2b06d203c4647842105de19242ae873b0c5600cc0af817b01ca0d3c004888f0b1617448148bf480670bbc2408223203e10ec21c8033012b1fec4168a09048d00ce315873b0f26223c04a80330b163c5c2e88881043104de00480b118b230ac1778a3706d22e3424080f7044611943c98cad12161bc418f84df0e760e441cb8cb503123c5a03dc00919863164237823d0fee32d403d8cac813f022c04f40f18902088c232879303660de43aa88c10f5a1fec3ff87fd0f7220bc42183450409027e15c8c38812b0bbc2328793104e0c6a03dc62b0039015e004802b149600d612b8bb68067209c0f4402b80123302006cc0b001300d4132825b04d60024527800d0056002401a826b04b60b6c52f8033006a096c135800d001200ac20b81e703ca015c534803b1926296202bc13700ad00ce006802b0fee01ec3208009006a09ac12d803314ba0bb407a859880af002401a826b00ad01ee004803504d6096c538400d938e00260048e0b012a00d41368009001a0fd41ca863d02ee096c83887f713ea16ac4fe809f13d601ec4f683e90822240204fc035001a09b400483f5072a1fdc838825b13f627d42e9816e812b00d41368009001a0fd41ca863d04b6382c0ac89fd20e21fdc52189f5078e16aa035c427051e04643708911013d01a63b18178806b01a401a822b01e101a601a8009045621fa01ac069006a03c2034c095006a01ac4e3802b01be0b6c20b814504aa2db40348325026e2e220a2c035138e00ac04a841705b6037c0358a8f00d20c945518137856e08d204ac51b006a05f409b89c70056079422c87f7136e01ac11a8145012a17945318a8302c62a5a0bec5d71515051601a8137138e00ac3fb89b700d602542f282cd14c62a0c3b182ef14f2107c2cb40958c4a025209bcb9104aa2aaa01ac00900d600d40ef89de806b002400683f5074e18f431290710fee06540a280350ba605f412c8551026d05f60069071001205143fb83f5074e28ec4f78223076228a4269817c832b002400687f7032a068412c8b8701f605620d0c2591721065600687f720e200241fa83a70c7a189451d8a3314620f1c50d417d801200341fa83a720e228cc2ae85d30fee28c4237863d0c4a1e4c0be8657144622a4455818720262144475810f01621cd44ec84f70f3504de0be8657032a22a447b829a80d701ac089813680d728e4004806a804300f401086db0e4d065617c846f044a2db40c384191e36001421641478112051a0c7ca0b0bd646a20bec63d02f905be1f585aa80d701ac554416980da07320acc15904b6096450d415993d209b45af41518ea2076a095c43b1b55049e1a483e2820334cc28f81b081e7074c86740af83ce05ec06d406b84aa09ac5c7406981be155c2cc806b0299015e12d8a6e8067296c12d8a82805700cc00481eb0056096c5508aab05a2170c5548057150615a41b1405780120b4401581eb054a233454b83b1154500ce00481eb0056096c55580090056096c0f58aa1071e2a2a015c00903d6015c0ca85c314d210ac034800903d606545358a67015e297c01983af14c200ac53840af801207ac53383eb14dd01a600481eb04ee299c0ca8a6b085629c4004859f14b9015e004819503d6170c5338a6b119a296c2d88a6e80a3038437e855700a2427c16c837509de1962028c63501c2)) (q (ReplayFast.packedGroup 6 0xef6122802b059204e417b43b1871a05f42418174817b02f405f81ca842711d4177821301d50ebe1d784c71de10ebe26283a4875b05f41d4c25306910e9626584cd0cb90a8e15185ce853b0e94263829c874f120432680ff048e1c2c3a943a5853a12f42648eea82ab055412342a385462e4a030c41f00c10e8e6b084a281a7034c1d0c3f107b50016227800507790e7e0f2809103a90e6e1a280ff06b90cd61be9013030e135423683348733219412d41f588da07d21cbc06b04c2027a1c9c1790056093418f405381b2014a1c8c43b13290e3e22f8fae858f021c04982c681c3038437e8c22801300242cd438d801223421c0c0090a690dde004852881970024065437580120e821b9c009118d0dc60048d0486df0024697436d801233c21b5c009193d0da6004895286c7002464b435d801229b21abc00915110d460048a20869f0024609434980122da21a2c00915190cfe0048c668657002466a431f80122caa18dc009146d0c5e0048a44862b002466c430f80122c12186c00918dd0c1e0048c9485ef002464742e18012326a16ec009148d0b5e0048cd085a300245d542cd80122ada164c00919690ade0048c62855f002466d42a18012337214dc00918850a560048bb085230024594428f8012334a146c00919750a260048cde84e30024138428380122b4a13dc009174509e60048b8084ef00245ba426d80122e32135c00913f109a60048aa684cb00244d3425b801232b212cc009183909560048c86849f002454a4245801231d211ec009153908ce0048abc8457002452b422180122aea10fc009143108560048c20840f0024622420580122d52101c009187507de0048c2a83d7002462041e980122a020f2c009180d07860048bde83b700245ea41d580122f2a0e9c0091811072e0048af28377002458741b980122cb20dbc009164106c60048afe835f002459241ad8012278a0d0c0091809066e0048c02833300245254195801231820c8c00915f106260048c6482fb002462c417980122eda0bbc009199905d60048cc282e300245dc416f8012335a0acc00919c105460048a4c828b0024634412f8012311a093c00918bd046621281d881171bec61f407b80ba01f41b040518872208201fc113007e00742118119030e0e9c1bf90130766034c1df83f101160852014c00901fa32ec0148009198631645c68cc101aa32b402885a88053002407e8cc3171a31642408cc118ea2c3c2318221197630ac1778029191e0de40d987550a2e01ec0fb8841024d00a600480fd161e002463a8cbb171a316461586510012330c38582ef198218cc23180d50ada09141658cad11f60c5c3fa8bf507ca00a465a410f86ce2e5a080c10105b103f607e811d012610a480b86e1214a04260ad8234813f002457340298aae405c00285f10a721b6404f82c9005200f42b2831481fb03f408e85f1021e093400481091745043e0048b210213155c00a40fd81fa093400484f30be22e6459f8093202e1b840a840fd801203f45694015814a00542fa40fd80122bfc5968b2b1652107458280d515f213ac57340f989ca036a06ac62f0f26192411184e70ada23ec480884d100216cc2ca4057801202dc01f801d074e03545228045155e015a06ac009016e293400480b7003a0e9c01f8a19149611e4325886511d223dc3d5856d0e0228845578057047a087c86740578012292c5138a470e7628b42028056816f00741d380fd016e01162f781891242035402282070eda267205bc009016e330c004801d074e02dc6608cb5171a002407c8c750cbe23a43fc88f7045a15fc0d1874d133903f600480b7007e00741d38c2b18ea32b407e804b196903f60048cc10de204241ce40b7801200fc00e83a71a5e095c05b8bb716aa2ee41b6868f16d203f40cc8bab12421cd4557810f170103f60048403080a2e041ae8c6a81ef002460e8c450cbe3102072c1891242433c2f686f30a220356665821702e203541f84095801230ac5128cc080af00245138a3704f628644fc8a4b00ae291c516888904461e4c47788f503320de441e80fc808b18dc0c48563219e17b4022848f07de08640e180e48107002459f402788de009c1df832a807f00741d3803f076611bc2f78095010641440698773003a0e9c1f883ef0436004c0458c6a812b00741d3803f07660514237823d0bde03dc06982d7047212440af8201012a4144391812e812b00245138a37145a101404a4145876617bc2378763038a148424880d3047d00fe00e83a7028a1d8c1d987f708de08f42f7810d07961dcc004801d074e0fc41f782190436004c0af808b1a0a00fc04a4145821a00741d383b3079603de1f8899c807f01ac12b803e8133002468840958012289c5258a2d057a291a035c00917e9015e0048a27012a292a01fc00901ee2da200ec06b00ae404c7b18d71150a04dc213801d0102061c23689b9225a00fc08b8098826f109c1c0817480d7015c809819101a601ac635410783b608d207dc75d0371015e004805718ea015c05b409180122fac60582dd1805015e0048091020e015c232801d01f604dc0d7814517022d54202836d09322ee20a2c10704ae03ea09bc1370012119412b8bb917022e8c317807f20e2321207dc0090122041c5168379080a27e46728a4c8123002400e810701f606bc0488d0d0012) (ReplayFast.packedGroup 6 0x42c0db80d5155e0a4204fc5c30376013407e8aaf00a70c3c02981a30376013414182530456029414885ef0bea027a029c1b90506014c1d3819080a706ec026831f08be0c3c141864d04a608ac05282910bde06e423b836d002a072c06280f50206091c3fd88011006047c43b88eb120206dc2ce83810f3e1e842bf84e7050e1cd4376874d0ab61b9c2e285cb0c020fc42d08053035e197c0d840c583760134187828304a608ac05282910bde00540e58303013d02960dc81bb009a0a0c129822b002a072c2d6813301fa06441d5809e802b382c00a830f014a06c42e180c50a7e027a062c283037203140dd40c982aa15f41a540a5837606e414180a5018b0b940c840a58b860054187804d050602940e281b9019223a447b901b0e02031404f40c98b86013418f8015061e197c43281af078e06da026c1bb009a0072052c38b037603f4129822a809b095c1414015879202f414181df003a06ec07181b904a608ac2f780c9084e01340db8557002a027a026c30510ca1bc4474801b11ee15fc04f874d05b2405c052804d0be903260dd80e30506094c115836d03be00743c9847303620de4202817f035e036c064819082ff06ec20280e30506094c11585ef03be007415e815f014a027a06dc7930376117406d81b70b3a219437884e711d223c41c7876910f60c24078c37b0a19036e2b185ef0aae036c0bf81bf05620862071c283052206cc32481df003a0f240dd83050372094c071875507d208ac47e826f0f8a03c40d7420d84461e5423d88fb11fa24043dc884310020f741a1822c822f18bc0dd84e700d1016e08b805b04d102de21c918880b7045c17b8407048900fe00e803f00b5026646a843920d500fe01f8098815301741db40958152083201fc1df007e02dc7b18094816b062c05a420d8a2a13c20cbc0cb02af094c13d40418c960d92013c04102ae01b41008027032d043e0bc839304a609f411040c3849a030c14f8348812302440f240f384f608141a0834881a315b415b406981861bc42864057888a2b8c0284001800201a406840258842109c0358025003a015c1cb4025823a074c3c98427004a01ac23981e108b60ddc106803103ce07540cd86f101e6180c80f823b087210f4058813b01062614111810f03b503ce01881d503a608340f3819b0de218bc21381e101e60684019839d11e221ec1bd8f7e846b177411a4069898a08d2025c48700d10116022804a80cb019402d424b86aa0e8a042c46d0109014e0468052848303642d740b7822602da076c673053100162208004809b0134076421f88ce0c2a10ec35d04ba0a0a107c26d04d209240dd41e98272066612982d0822f0c3408b4187877a09a20adc6f104f5049e093824a82a306240f4411b875a0d12080d0a5053902fe2f182348177108421488668093059c00583f90876012204ac1130176061c3f1809504ae02fa077c55d067102ee08d8427022608d405d80ef078604040ad854f092e1564781411180da0e1a023c56106bd003e026800f008d007e2b081488033007c00c8110801f036446a800e818f031c0a641378c2615ac26b8012825b1c641ba4117847a1014127410d848a0a3412f817481c706c40dd81b9061e13fc1484033892e08d200ec05b0066038c70583af003900ce086821f02a2066418d845f1c16038c23685b705ba18ac02d801d030e109c09b85ef1ec6404c81e83db04d6087418b80b10c06180489686f100660b2c1a8870104a104360718e0b00b60f8400e40e39c160c6c02b805a81a711b4120401d9c1600741ca40bf817e0c147b19013030e109c00e82950bde087489683af02f209ec058813708da09b414f8349022e020a05fc205021a061c09684d5052a09ac05f80e301a50436102810d1c1504b626a801c806b00d4096820f040a01d4041420f82f20b6c13d886511d223dc18e412d84da00d40bc845f071a0d242e1836d021a0814177836702e20c74325870b11fe240c176882f0f960d3486182a9041e04b413c410d8712020a01ac26d069209ac0868e0b00b600d40c38f6304f622ec10283b307960e8214ec29d0469008e3748022874b1b543b0870f05821b121bac3a504690ce63c984e712ee1a220c4c06b028b094c04140c5890e0312093c34907520d1412b824d06a2064419c8165056e197c39d88ef112205142e885ef0312049c2ae858b0b0e057c24b81e7032905161a4825706a20ea41a2824d0322059415b865f11d21fe40a2864f03b6024c291843f0346050c07a8154867318cc0c8862b0c5e0adc2528194863b0d242b6817085eb05340a580cf0cb109861ba825a82ef117c23381f682b706bc13082c88177044c05d410184b609840db40bd817a00d401540bd8056066417a822103a602f480b83890dc210a4049826f02ee42940ad40bd83320bd411081d3202e1b842148093005604042ab875102b605da05dc0bd0176080a17ac17904a600aa156c8eb104e119c3d188b90639097e12f82f684a3045c4f082f50559025618d81df04a20c6c05b80bf003a0a3419c81870c720f6c0e183bf01290ebe0c381c507b50946128831a874b0e9426483ae85631dfc15843c78a72196a1c3c0110135073622b8387039906b62438eca817f044c80980b6817702ec18b80c3035902ee05f80bb036d0f167e381ef1e950c36204840b0619))) (q (q (ReplayFast.packedGroup 6 0x45a022c017017a150400785570066018c2db807f03ee04bc12c8253083a032c022829a80ff00cc00b80bd0de2219402cc8f110f618dc00b80bd0c5e15042738f7f0a1a12540588899047e15dc21c843d02860d8438b805880c705dc13c826d04f6018c102862f002a1bc443284e70b6e23bc47888f504ee20f443d87cb080a0de4286813501620c4c60d889880c718c40bc8063040901de31880bd042a018e2738358807712140aa40338aae003c2a08033019600ec031801700fe0262036c62f02ee05d40fb826d03220bca031c541001e155c05e8033019600ec03f4033801e02cc03b8017017a155c2a0803304a601b412d40338aae1504168827b0c5600cc03140778aae003c2a08099012a02cc03b88650066027203bc62f0de201da01dc03b001e02640bb85570a82020404a862f02f600cc3d0809da0aa034204cc159040e00ac19f82e502f1020604a862f010102560b781950406096c172827a81030ec403b86f1025e0d3c273870b0fb203fc102407782ee3e1a01dc077007501fe0ea81a102da066c315806280ef155c04985ef0dc204dc80b403b802e02f40078557073e024c00b80bd001e155c370901708521d4401d81090a8207dc12d80c504c20a1201dc4290dc2003c01d8121035d00ee1da86e1002e02f400781770aae404c81e84270786050406b80cd0c3e028c084873502ea0bdc03f828c802f003c2ab8017007613ac557811d0102038a01dc5570196005c0078077005a15042ab8017001e01dc01d809f019500ee065803b0de2055a01dc0cb02ae032c01d8033033100ee317803a80ef15040fb825b005601b6062862f00c71bc401dc4e7063100b61298204802f005c243802d0a72169419040178e3a00b4243854300760d7c15f82c1002d00b601685c2807700b42e18103020a04fc210809c805b18dc016813d0aee08ea016c06d090e06b41ad836102e61c3403b80630ac6050c06b80cd093a00ec01640778c6e0504867823b0326026a031c6510c6e08940318143088202548cb81fe80db18dc1128557087a114c17f830109e201dc0a0813d01ae407c0318297057e1c6c03686510b22164c0834077887a3422036c49d00ed005e05d809c801f026408e800f05f206ec04c855708de08440fe84e3054a005c466832d0e420da40da81b100d9003e0dd8099001e050403781cb08de00c44388238801f02640dd800f15d20742007c0990376047411280dd08de233418882390286180c3008607001e262432c80ab04c6133c151814e83a3050c06e811c8397026408e41c585fa01540b341bb8aae02640cd84e70376076c2a0800d09061c2c3ec80ff010506ee38e87230375005e06e846f03fa0d1c00b8238837741641af813d00a106ce126801483530dac1b7826c82ab139c17841378ea2041a04cc71d0131046606e85c2817f11bc2e140998aae0464049813f0282032c04c81a9119a04dc0aa85f3017e355c1d641a99c5604620aac11902820b3c244409986be0b3c04c41378232023c09f8089028204dc049846f00ea233418881550c024424261419f84a609e208cc1a90dc204642ab81b3033e041c2e181b984960374304808b0959067e2ab81a90366032c37081b90376107c2e188cd018a067c03641bb877a17ac08641b981961b8412e8015119a092c3c5810883671b8480b84290ea2041c03685f10363042406241a98dc2155c201819f020e06a42f78109035f04c414641a9820e174420181d905d2032c02d81ef0572170c084846f00c600ac12280c505ce0b220cfc2930ea2239c0cf82ea832305d4385817c82ff06a4136417b80660abc37881ea82db0684019819a82ab050411c4153859209140b6802a829f17cc8d8810680830d9c02040d181a20a82099c8fb063902fe05f82350629048604990170c2e0422077c25305a20a540b68276804b024c01240e38106088c07140e99996079c2cc87f70aae037c0bd8215194a15841b38bcc81c707840cd81a103a607540f286450c521cec07740a188b61194015406d9dc615547f240638c6e099c0fc40598e36028409f805901c603a403187db1e89018e0998121041201b40a0806307b21f6c78881d11f5904ce3ed8fdc80c704fc090806302260cec3ed8fef0d6e14ba090c7db1f8102de05b8d090b85047e05b806481d30164104806d028204fc7e78f3b1e123ee47ff8f95103242041f38f9b07b203a47f340e381420164104814102261b040da80e3023e1f6c7e78f091f3604847f340e385a612c2050c0a10d82038c3ed8133036a047a071c13f02823f3c79d8f091ef2090c07181b51f360cbc25b83131eae296c0a781e31fcd038e7e7811303ae024c01282c712e63f9c19b83c90916038a050c141027e054c3ed81131fba3c447a28f811f82028440440638fb6018c7a2415382263f3c79d8f091ef2179c7dc4133812600947ee8fef091601aa08fc11f1de6155c06581ed03f63d7485182311ffd047e7d68fdd02823c44197831306ae02ce102825303ed016608f80b300b1047e7fc87db201d042e7e482311dbd029e22f80a681c7090c0a9880504e1025e04b8471044d016602c8ffe81b73db47b480391ed50356236814d0472022411b8034818b0b24019825a814b049c19f409f84a605e2026c24904d1005604f80530506013418f8015039606e42e182290322) (ReplayFast.packedGroup 6 0x54271805301ea00cc00e800d00320792006c033003a23043fd880111d624041f480590b0a0032029c033003a003c126801509c634cc2cc839e803f007c019801d00020094023803b001e0084126814b029a0054082810301ae0b7c1f8878b042d007e023803b0066007400780210002093400a801f038606fc0ff8149029a02342b0401f800200cc00e803b001e17bc10d821907de023404382df003d00ee01d8047805e020a01dc033003a003c0108001007600b40d9403b804200bc018c1d503b60b94006402f8066007400c8000805b0374018814c80430004019801d00d6006600780930dc2014c80b40138db61b540f9805d09da0082000c01905ee05d41348001051a04342de82c90b6e170a000c00102a10026019801d001e09b447d890111d6200404c822c800300640ba864b04d2020413681a9000223a43fc88f7045a14f43d540018b860064136817500120114019801d0002004c12d837b10ca00bc01d81f70dda01c2009c6e100660074007827301c2037c31c86ed02ee018c292879d0c56184c39a8275059100063708033003a003c2e18003003209b40ba82f70012011401680df00d205dc0fb806302c618ac08d82c9002617ac02d861700021bb43ce87350b120ad4023406981be1b84007822508de1bf42d480e70252063a031c26d05ee00cc00e817703ee1e840b186ed02361c9c0098701048a0de410f402d8066007412d81b9005900be019801d0c5e21943d081f708ca01d4122402d90ca07da00cc02f006600740078045001206a403f864b0b86018c0a8825304f2006401683670236159c03980df00d101ce019801d0292040c042832503d209da00cc033003a003c23780dd119a08bc1088449127a08e400c819c80e3084408d406982ae219447488f70dc20cca031c0cb0066007400785c301be00bc31c8a77047a011416d81e70b3217fc02d824f02be15dc03182bd14f9013e00a824d04ba0d72017c02f0b85004e20b863901be07d4069842503020224009402f805e00cc00e800f00fe013c1ae80cb06ae0b9406f86390236054420b806301a604140a34063819608f40228033003a016c1278063059a0c8c15e406380660074065841701be003c034404f805e0024027802d00c60d9c1d64063833e018c019801d082e054406f800f008a094c13b81e900d3159c192406380660b6c00e404f80fe00bc376804500d223a447b856d02360544027804500d223a447b88f110f6055c019801d001e067c27380450c5e00cc00e825307d20a542b384bb01aa02c4078404f808a055c129827904ee07a41bd8062805f1bb402286fd0196013c03f8069005e0eb2034c45f1736055a027c0cb0066007400780450066007406e846f04a601a418881490472041411b4009806600740078151008a00cc00e800908be11940bb8469048a01d400a400982a200cc370807f0c96013c0d48045003a002417b826904da020403888e900e62404400822d0b86026607a822f0b320e640fb40738f561ea41f487010e9a0a3439386ed0f421e743158735013e0b22038c269010209b432587f911ee02642ca87ab1ed2046c380807120e60f12004c15100661b8403f864b009e06a4022801d0012094c13c84f504ba102414a80151f8e1234053885710b2046c47b88eb0f561c0429b87271e621bb403981030f421e74315873502460b42004c1510dc201fc0d480450196027442b885911ee23ac3d587a90e021d3400487270dda1e843ce862b0e6a0b3404fc5eb0f1d02760d48033003a12342e6805a80ff01dc0ba404f82a206a4022840300fe1e243bf84250f16011c027807780ee05c2027c45f091a2164475885711ee00cc00e864b014e1eac08d870106be1c9c08181050dda1e8429d862b002a013c09181990599013e1b981cf01b5011e0d48033003a0bdc0ba826904da083c12281870102043405083790c6e158c2d089c9009e060c023820d023615dc05b85670229011e3258033003a15b43d5811b0e02011a04cc64b0ff223dc51e8246810305fc17b407f82a20b4c16a878b06e901f6466850a80ef094c11940698066007413c821d04ee04e446682d080b304bc432816e80a70dd42f88100808b011401580bd0066043c00e4045817a00cc0bc801d0056094c1108045002a056402c805301490166019801d001e05e417281d3079e081a029c4eb03a501160bc824d0055004e17481f1002501060208356807f01f40544033822600fa011c40b04ed005e011833080270ad4009400f8aae150400b800f06560cfc0bc803b02b1003e0198557001e01140fb82050416094c06590cf02820394098829a808b003c0bb8793002e00cc2b885570a82011412d826502fa139c31786f110ca0bbc47488f10ff221ec08b850d0b6e02c406080b9048a433c065826d0446193424085950ed221440d581a7034a14ca022c0170066155c2a08045032a139c31786f110ca23c443d850d00d202c400a90cf0235011600b80330aae0114432829f11d2030c05888f7002a433c06582530639011600b8557001e025200bc00f002e02f401985570a82018c022825b02de0c1c129824d019606dc867844702820954072841d051d011600b80bd0066003c2a08045042a01dc378886500b20c3a022c017017a150400785570066018c02280530416219412688f110f6)) (q (ReplayFast.packedGroup 6 0x44404d806f038a0ff43b0875d00ce007e08c83308037004c20d804300122abc04d83ff00de237a009c003001201ac0188082802310ec09584dd07f100362e08003801205440098033003a003c00084870842186c00887190066007400780010022004c2108579082e00240ae848706ea021c1908003037a05ac1a980970019004e019801d0002011401280cb0842007c008870100560064009813108be0a2414a828f05e60a6a009c229054a03f2008c033003a003c0088001090e1c9c2a1876f0f0e1e2436d86d500261394190801b018e01ea00dc033003a004400780010e4e00843b78789058a0afc243801309ca150c29080fb0c06008c0ff8184802700cc00e800f00221c9c3b78789058a0afc0108487004a032c00d8012805700040048aaf02a100960048188804300cc00e800f0ef61c9a008c00100660074008800b004a0024010816502390096243800f00f203e2010c0210047002408e4021806600740058009001e09f40168aaf01c5007e019801d0c5e18cc315801502ca15e416b401b870a07341454019801201aa008c42100170544004c6e1002200bc20f800901da0acc17183a50d3200fa004c033003a0064017841f00221b8400d87610576002425a85c7001610e40324009805e107c00d876105760ff4019801d0dc20a9c17180090032004437e892306520c9c065825300fa087200dc0110036019c01784e900221bdc37d80550066007400c86fd01960024022800f0b86090403a80dd062211bc11c86030c02442424f85c901dd006e004804508be00cc00e801900ee00bc20f836f00221bb400d835d01960d141ab864f00f200f4177836709d20b3431587a111d2170c3fc882b0b3203d4064401b801200cc00e8019005e107c00886ed003601142e18253091608141a4802305de0df42db846d05a218ac1568132803700240228033003a006400886ed0b86094c102834901e60d9c16d821304ed00260108033003a006400485c2802f01341364009883e0044376801b0dc200241be846d002e121c07682b3142e1f94030401780660074015800906fa107c42f82c90c5601d40bb817504da0044376819105950026019801d0032107c00886e1002e00240c882b3054a171a00bc033003a091420f80110dda00d43b1802b08ca05f40ba826d006600ac00e81910596165c30f82ef062207da008c6e10066007400c800f0e4e1c040228001083e00443b18035003e05f41368175203623ec47585c30072091432f82c909d2005c01240398066007400c80010022007c0ba826d0b8600d40be8763083e01d4012c1f705de165a00fc033003a000400880350032007c012821c806b1d8c20f804b056630cc1c182ab0ac100961b78033003a003c00c80770dc21c9c380801f0c961eac48187cb06ba0044000841f0692170400b80350071007e019801d001e006403b800100221d8c20f86e10e4e1c0480d8901100200940d1812b00a50046019801d0032003c37087270e02002403b80450022010480d8901100200940d1845f059618cc00a862f003e0b6c0cb404182620a52008c033003a003c00c86e10e4e1c04004807706de004432587ab12061f2c020804f0b8611b4029c25300ca032a027c001083e0df40d1851d0066007400c835d0692170c03a820503c603aa020c033003a006400786e10e4e1c04004836f00ee192c3d589011002004401285c30066007400c804508da01d410286f100ca09ea012c033003a08b407a85c304a616640654009808a09b40ba8269051a406c0d580090b850046019801d003200440d1801f04da09a40d5828c803f00cc00e800f0002107c02286e10e4e1c0400c836f00ee117c32587ab11f623ac00f87350ece1f543cf82c30256005431785c1002e025406f87d0803f0dbc019801d001e006403b86e10e4e1c0432587ab12061f2c000841f008a007c3b882c30b82009200fc36f00660074007801900ee1b8439387010c961eac48187cb0002107c022812d0f1e023c3ae801f004b049c0128017009d00ee126821c804b00ec012401f8a3a0eec5754011806600740078001083e011437087270e02006400f80110082121c386870f0566141417182e90d3e130486a8169024a0e0c543874d0ee2169c023836f00ee1e9c47d890100a623ac40080f5027603dc116852702b5014e022811f01de032a023c26902a60a32020c01f006600740078001083e011437087270e0200642e0805f0b86005c2cc80cb012a01040364017801e0374237808b0252005a00fc033003a003c000841f0dc21c9c3808019003e1dc4161812b07fa1b04388804709b60b3c17a4047808a0094020806d00ca096a020c3b10002011403b81270c961eac48187cb0077094c01cc02301d60812012c26904660d141cd8040803f00cc00e800f0002107c37080db003e122c0d7401f9ede3dcc01c8f70801b00cc00e8219004a085a000c047007600cc00e800f00420004006848b049a005400c8033003a138c2018371031a294c7b1901306fe066c1e180cd06f60c84085400d808e00ec0228021000206a400f800d06c60b84019801d001e016442b805311ee14f480d405988be00cc00e824d091a005407484e3042a0064048405385c219341118033003a215c3e587f911ee091c2bf824d0b6a005414380af060d0036019801d049a) (q (ReplayFast.packedGroup 4 0xcc00e8aaf0ec6001c38a800b00221e2c00c801b0392172a00dc0010ec6004c019801d0036112c22282fb0802071c24e80372129006e0008aaf0066007400f8012803302fc009401187fa059c0e481c7006e0cc40288010801701bc54c40078012001400180010ec600cc00e800f0026002c003806f126a1c9c56c801908de037402b839107f6009c11c401980022abc2e1400780021d8c0038013001200cc00e800f07fa059c0e481c7006e0064033872700a2012200cc009002600cc00e800500022abc00786d50e4e2b640b085c2801700240098033003a0004557800f000e1e2439380670772026c7cf85c301b20cf2003c001070a1d7400584570efe001a005c0050026000c019801d001e002c006c02d0051001e0038009000a2b64019801d0002000c3378dc30cce004c0e281610239001e0068003001219bc6e180010eba00140098033003a003c39387890092001c22640058002006c0098033003a106c0218003008a0df4496846b0012003c010833503ba021c32880150b52006431d8005004a2a6449a87270dda14ec47488f7049a0c72002c08705020df423581c1040206f400283c106420524056856e804b004c20d837d125a0714019801d010e11ac1fe87610eba019c19880cf031602d43b583c08043004c0048033003a) (ReplayFast.packedGroup 2 0x66007400780130002000c08c814c800700cc00e8013001e00b40114001800a00040018007002a00ec0018016800f00140008003002600cc00e8007119a011a003c009002600cc00e800504fe000400181450195000e009800300660074007800c8003000400980030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33858 : (runProg 6 (evenMask 217) (s33858,get4 s33858 0) p33858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h35 h39 h79 h80 h88 h100 h103 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s33858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,Z7761,(R u1 Z3 1)⟩,⟨Z593,(R Z4785 u20 20),Z593,Z593⟩,⟨Z1412,(R (R (R Z5380 u20 20) u100 100) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z6371,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3682,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4947 u20 20) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5615 u100 100) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),Z6554,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z321,Z3885,Z321,Z321⟩,⟨(R u93 Z1083 93),(R Z5127 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,Z5978,Z1937,Z1937⟩,⟨Z2787,Z6982,Z2787,Z2787⟩⟩,⟨⟨Z491,(R (R Z4308 u20 20) u126 126),Z491,Z491⟩,⟨(R u93 Z1287 93),(R (R Z5253 u79 79) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z6132,Z2152,Z2152⟩,⟨(R u124 Z3092 124),Z7383,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4821 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1449 124),(R Z5449 u112 112),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2330 45),Z6418,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3738,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z931,(R Z5003 u96 96),Z931,Z931⟩,⟨(R Z1735 u33 33),(R (R Z5711 u96 96) u100 100),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2574,Z6630,Z2574,Z2574⟩⟩,⟨⟨Z360,(R Z4082 u100 100),Z360,Z360⟩,⟨Z1120,(R Z5160 u112 112),Z1120,Z1120⟩,⟨Z1969,Z6014,Z1969,Z1969⟩,⟨(R u120 Z2878 120),Z7085,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z511,(R Z4520 u96 96),Z511,Z511⟩,⟨Z1327,(R Z5279 u79 79),Z1327,Z1327⟩,⟨Z2183,(R Z6186 u88 88),Z2183,Z2183⟩,⟨(R Z3182 u64 64),Z7541,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z722,(R (R Z4863 u100 100) u112 112),Z722,Z722⟩,⟨(R u93 Z1488 93),(R Z5489 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R Z6464 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z266,Z3795,Z266,Z266⟩,⟨Z980,(R Z5058 u79 79),Z980,Z980⟩,⟨(R u35 Z1821 35),(R (R (R Z5745 u96 96) u112 112) u126 126),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2614 113),Z6676,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z392,(R Z4172 u112 112),Z392,Z392⟩,⟨Z1158,(R (R (R Z5206 u20 20) u79 79) u126 126),Z1158,Z1158⟩,⟨Z2030,(R Z6056 u88 88),Z2030,Z2030⟩,⟨(R u124 Z2975 124),Z7152,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z546,(R Z4656 u112 112),Z546,Z546⟩,⟨Z1356,(R Z5315 u20 20),Z1356,Z1356⟩,⟨Z2222,Z6228,Z2222,Z2222⟩,⟨Z3327,Z7618,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u16 Z791 16),(R Z4925 u79 79),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1505 29),(R Z5554 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6504,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z289,Z3857,Z289,Z289⟩,⟨(R Z1036 u88 88),(R (R Z5077 u20 20) u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1837,(R (R (R Z5868 u112 112) u126 126) u127 127),Z1837,Z1837⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z6823 u88 88),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z460,(R (R Z4248 u79 79) u126 126),Z460,Z460⟩,⟨(R Z1198 u88 88),(R (R Z5225 u79 79) u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2107 u33 33),Z6094,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u124 Z3034 124),Z7285,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4758 u100 100),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1383,(R (R Z5350 u20 20) u126 126),Z1383,Z1383⟩,⟨Z2255,Z6274,Z2255,Z2255⟩,⟨Z3376,Z7689,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,Z7800,(R u1 Z12 1)⟩,⟨Z600,(R (R Z4789 u20 20) u100 100),Z600,Z600⟩,⟨Z1419,(R (R (R Z5410 u20 20) u112 112) u126 126),Z1419,Z1419⟩,⟨(R u109 Z2317 109),Z6380,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z173,Z3703,Z173,Z173⟩,⟨(R Z906 u20 20),(R Z4961 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u16 Z1612 16),(R (R Z5653 u96 96) u100 100),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2531 49),Z6602,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3990,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1098,(R Z5139 u96 96),Z1098,Z1098⟩,⟨Z1946,Z5986,Z1946,Z1946⟩,⟨Z2805,Z6996,Z2805,Z2805⟩⟩,⟨⟨Z498,Z4318,Z498,Z498⟩,⟨Z1304,(R (R Z5261 u79 79) u96 96),Z1304,Z1304⟩,⟨Z2158,Z6144,Z2158,Z2158⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7504 u88 88),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4838 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1459 124),(R Z5458 u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2334 45),Z6428,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z936,(R (R Z5010 u96 96) u126 126),Z936,Z936⟩,⟨(R Z1759 u100 100),(R Z5718 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6640,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4102 u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1140,(R Z5178 u112 112),Z1140,Z1140⟩,⟨Z1974,Z6022,Z1974,Z1974⟩,⟨Z2893,Z7091,Z2893,Z2893⟩⟩,⟨⟨Z518,(R (R Z4534 u96 96) u112 112),Z518,Z518⟩,⟨Z1332,(R Z5292 u79 79),Z1332,Z1332⟩,⟨Z2187,Z6196,Z2187,Z2187⟩,⟨(R Z3234 u64 64),Z7546,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u16 Z778 16),(R Z4889 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1492 93),(R Z5510 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),(R Z6472 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z270,Z3811,Z270,Z270⟩,⟨Z986,(R (R Z5062 u79 79) u96 96),Z986,Z986⟩,⟨(R u35 Z1825 35),(R (R Z5769 u100 100) u112 112),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6682,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4196 u79 79),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1167,(R Z5210 u79 79),Z1167,Z1167⟩,⟨(R u39 Z2035 39),Z6064,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2988 124),Z7207,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z558,Z4737,Z558,Z558⟩,⟨Z1360,(R Z5321 u20 20),Z1360,Z1360⟩,⟨Z2238,Z6244,Z2238,Z2238⟩,⟨Z3337,(R Z7644 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3641,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u16 Z795 16),(R Z4930 u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1510 29),(R (R Z5580 u112 112) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),Z6516,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z294,Z3873,Z294,Z294⟩,⟨(R Z1040 u88 88),Z5088,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1880 45),Z5939,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2720 113),Z6841,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z471,(R Z4260 u20 20),Z471,Z471⟩,⟨Z1204,(R (R Z5230 u79 79) u112 112),Z1204,Z1204⟩,⟨(R u109 Z2121 109),Z6106,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3080 124),(R Z7335 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z574,(R Z4770 u79 79),Z574,Z574⟩,⟨Z1392,(R Z5357 u20 20),Z1392,Z1392⟩,⟨(R Z2268 u60 60),Z6284,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3413,Z7694,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z7819,(R u65 Z21 65)⟩,⟨Z607,Z4800,Z607,Z607⟩,⟨(R (R Z1437 u20 20) u60 60),Z5422,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z6388,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z181,Z3710,Z181,Z181⟩,⟨Z921,(R Z4981 u100 100),Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5661 u96 96) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6610,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4025,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1106,(R (R Z5146 u96 96) u126 126),Z1106,Z1106⟩,⟨Z1950,Z5998,Z1950,Z1950⟩,⟨(R (R Z2839 u103 103) u127 127),Z7022,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z502,Z4334,Z502,Z502⟩,⟨Z1311,(R (R (R Z5267 u79 79) u96 96) u127 127),Z1311,Z1311⟩,⟨Z2166,Z6154,Z2166,Z2166⟩,⟨Z3105,Z7515,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 Z686 16),(R Z4850 u96 96),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u29 Z1475 29),(R Z5464 u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),Z6436,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨Z962,(R (R Z5016 u100 100) u112 112),Z962,Z962⟩,⟨Z1763,(R (R Z5724 u96 96) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2588 49),Z6656,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z369,Z4130,Z369,Z369⟩,⟨(R Z1145 u88 88),(R (R Z5194 u20 20) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1981 39),Z6036,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2927 113),(R Z7107 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z528,(R Z4554 u100 100),Z528,Z528⟩,⟨Z1344,(R (R Z5298 u79 79) u112 112),Z1344,Z1344⟩,⟨(R u35 Z2198 35),Z6208,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3318,(R Z7571 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u16 Z782 16),Z4906,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1496 93),(R (R Z5532 u96 96) u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R (R Z2433 u79 79) u103 103) u112 112) u127 127),(R Z6480 u88 88),(R (R (R (R Z2433 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2433 u79 79) u103 103) u112 112) u127 127)⟩⟩,⟨⟨Z277,Z3830,Z277,Z277⟩,⟨Z1019,(R Z5067 u79 79),Z1019,Z1019⟩,⟨Z1829,(R Z5797 u112 112),Z1829,Z1829⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6692,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4212 u79 79) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1174,(R Z5215 u79 79),Z1174,Z1174⟩,⟨Z2045,Z6076,Z2045,Z2045⟩,⟨Z3015,Z7245,Z3015,Z3015⟩⟩,⟨⟨Z562,Z4744,Z562,Z562⟩,⟨Z1368,(R (R Z5330 u20 20) u100 100),Z1368,Z1368⟩,⟨Z2242,Z6254,Z2242,Z2242⟩,⟨Z3353,(R Z7649 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u16 Z802 16),(R (R Z4936 u79 79) u127 127),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z5598 u96 96) u100 100),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u113 Z2513 113),Z6538,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z298,Z3877,Z298,Z298⟩,⟨(R u29 Z1050 29),Z5093,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1920 u103 103),Z5958,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,Z6863,Z2754,Z2754⟩⟩,⟨⟨Z480,(R (R Z4270 u20 20) u96 96),Z480,Z480⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5238 u79 79),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2136,Z6115,Z2136,Z2136⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7346,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4774 u79 79) u100 100),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1400,(R (R Z5366 u20 20) u96 96),Z1400,Z1400⟩,⟨(R u124 Z2284 124),(R Z6354 u88 88),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3427,Z7725,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7844,(R u65 Z25 65)⟩,⟨(R Z614 u80 80),(R Z4808 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1442,Z5434,Z1442,Z1442⟩,⟨(R u109 Z2325 109),(R Z6404 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z190 u100 100),Z3729,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z925,(R Z4992 u100 100),Z925,Z925⟩,⟨Z1729,(R Z5696 u126 126),Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z6618,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z356,Z4062,Z356,Z356⟩,⟨Z1114,(R Z5151 u100 100),Z1114,Z1114⟩,⟨Z1962,Z6006,Z1962,Z1962⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7054,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z507,Z4388,Z507,Z507⟩,⟨Z1319,(R (R (R Z5272 u79 79) u100 100) u112 112),Z1319,Z1319⟩,⟨Z2177,Z6178,Z2177,Z2177⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7525,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z718 u80 80),(R (R Z4857 u96 96) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),Z5474,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),(R Z6452 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z257,Z3773,Z257,Z257⟩,⟨Z970,(R Z5042 u112 112),Z970,Z970⟩,⟨(R u39 (R u35 Z1783 35) 39),(R (R Z5737 u96 96) u127 127),(R u39 (R u35 Z1783 35) 39),(R u39 (R u35 Z1783 35) 39)⟩,⟨(R u113 Z2602 113),Z6664,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4148 u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1151,(R (R Z5199 u20 20) u79 79),Z1151,Z1151⟩,⟨(R u39 (R u35 Z1989 35) 39),Z6048,(R u39 (R u35 Z1989 35) 39),(R u39 (R u35 Z1989 35) 39)⟩,⟨Z2964,Z7131,Z2964,Z2964⟩⟩,⟨⟨Z536,(R (R Z4570 u100 100) u112 112),Z536,Z536⟩,⟨Z1350,(R (R (R Z5306 u79 79) u112 112) u127 127),Z1350,Z1350⟩,⟨(R u35 Z2207 35),Z6218,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3323,Z7592,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u16 Z786 16),(R (R Z4921 u20 20) u79 79),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1500,(R (R Z5537 u96 96) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R Z6488 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z285,Z3850,Z285,Z285⟩,⟨Z1029,(R Z5073 u20 20),Z1029,Z1029⟩,⟨Z1833,(R Z5838 u112 112),Z1833,Z1833⟩,⟨(R u124 Z2663 124),Z6723,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4228 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1194,(R (R Z5221 u79 79) u127 127),Z1194,Z1194⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),Z6084,(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,⟨(R Z3023 u60 60),Z7272,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4752 u20 20),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1377,(R (R Z5341 u20 20) u96 96),Z1377,Z1377⟩,⟨Z2247,Z6266,Z2247,Z2247⟩,⟨Z3366,(R Z7668 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z141,Z3674,Z141,Z141⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4941 u20 20) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),(R Z5608 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2523 49),Z6546,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3881,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1070 93),(R Z5110 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1931,Z5966,Z1931,Z1931⟩,⟨(R u120 Z2772 120),Z6951,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z485,(R Z4280 u20 20),Z485,Z485⟩,⟨(R u29 Z1255 29),(R (R Z5246 u79 79) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,(R Z6122 u88 88),Z2145,Z2145⟩,⟨(R u124 Z3088 124),Z7357,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4779 u79 79) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1408,(R (R Z5373 u20 20) u100 100),Z1408,Z1408⟩,⟨(R u45 Z2302 45),Z6362,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3460,Z7749,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,Z7797,(R u1 Z5 1)⟩,⟨Z594,(R Z4786 u20 20),Z594,Z594⟩,⟨Z1413,(R (R Z5385 u20 20) u112 112),Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6372,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3684,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z883,(R Z4955 u96 96),Z883,Z883⟩,⟨(R u29 Z1568 29),(R (R Z5616 u100 100) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),Z6556,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z329,Z3886,Z329,Z329⟩,⟨Z1091,Z5132,Z1091,Z1091⟩,⟨Z1940,Z5980,Z1940,Z1940⟩,⟨(R u39 Z2801 39),Z6993,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z492,(R (R Z4312 u20 20) u127 127),Z492,Z492⟩,⟨(R u93 Z1292 93),(R (R Z5256 u79 79) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2154,Z6138,Z2154,Z2154⟩,⟨(R u124 Z3093 124),Z7390,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4827 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1453,(R (R Z5454 u96 96) u100 100),Z1453,Z1453⟩,⟨(R u45 Z2331 45),Z6420,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z932,(R Z5005 u96 96),Z932,Z932⟩,⟨(R Z1736 u33 33),(R (R (R Z5712 u96 96) u100 100) u112 112),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2575,Z6632,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z361 16),Z4094,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1127,(R Z5163 u126 126),Z1127,Z1127⟩,⟨Z1971,Z6016,Z1971,Z1971⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7087,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z512,(R Z4528 u96 96),Z512,Z512⟩,⟨Z1328,(R (R Z5280 u79 79) u112 112),Z1328,Z1328⟩,⟨Z2184,(R Z6188 u88 88),Z2184,Z2184⟩,⟨Z3183,Z7542,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u16 Z729 16),Z4869,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1489 93),(R Z5494 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R Z6466 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z267,Z3797,Z267,Z267⟩,⟨Z983,(R Z5059 u79 79),Z983,Z983⟩,⟨(R u35 Z1822 35),(R (R (R Z5746 u96 96) u112 112) u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2616 113),Z6678,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4190 u20 20) u79 79),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1160,(R (R (R Z5207 u20 20) u79 79) u127 127),Z1160,Z1160⟩,⟨(R u39 Z2031 39),Z6058,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2976 124),Z7154,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z547,(R Z4676 u112 112),Z547,Z547⟩,⟨Z1357,(R (R Z5316 u20 20) u96 96),Z1357,Z1357⟩,⟨Z2225,Z6238,Z2225,Z2225⟩,⟨Z3328,Z7625,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3635,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u16 Z792 16),(R (R Z4926 u79 79) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1506 29),(R Z5567 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),Z6508,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,⟨(R Z1037 u88 88),(R (R Z5078 u20 20) u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1838,Z5886,Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z6829,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z462,(R Z4254 u20 20),Z462,Z462⟩,⟨(R Z1199 u88 88),(R Z5226 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2110 109),Z6096,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3035 124),Z7312,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4763 u112 112),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1386,(R (R Z5351 u20 20) u127 127),Z1386,Z1386⟩,⟨Z2257,Z6276,Z2257,Z2257⟩,⟨Z3378,Z7690,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3488,Z7801,(R (R u1 Z18 1) u33 33)⟩,⟨Z601,(R Z4790 u20 20),Z601,Z601⟩,⟨Z1425,(R (R (R Z5411 u20 20) u112 112) u127 127),Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z6382,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z175,Z3706,Z175,Z175⟩,⟨(R Z907 u20 20),(R Z4968 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u16 Z1623 16),(R Z5654 u96 96),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2532 49),Z6604,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3994,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1099,(R Z5141 u96 96),Z1099,Z1099⟩,⟨Z1947,Z5988,Z1947,Z1947⟩,⟨(R u39 Z2807 39),Z7011,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z499,(R Z4328 u96 96),Z499,Z499⟩,⟨Z1307,(R (R Z5262 u79 79) u96 96),Z1307,Z1307⟩,⟨Z2159,Z6146,Z2159,Z2159⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7505 u88 88),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z671,Z4843,Z671,Z671⟩,⟨(R u29 Z1469 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),Z6430,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z957 u20 20),(R (R Z5011 u96 96) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1760 u100 100),(R Z5719 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2579 49),Z6644,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,(R Z4104 u112 112),Z365,Z365⟩,⟨(R Z1142 u88 88),(R (R Z5185 u112 112) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,Z6024,Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z7092,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z519,(R (R Z4536 u96 96) u112 112),Z519,Z519⟩,⟨Z1333,(R (R Z5293 u79 79) u112 112),Z1333,Z1333⟩,⟨Z2188,Z6202,Z2188,Z2188⟩,⟨(R Z3235 u64 64),Z7547,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u16 Z779 16),(R (R Z4896 u112 112) u126 126),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1493 93),(R Z5516 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6474 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z273,Z3813,Z273,Z273⟩,⟨Z988,(R (R Z5063 u79 79) u100 100),Z988,Z988⟩,⟨(R u35 Z1826 35),(R (R Z5774 u100 100) u112 112),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6683,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4204 u79 79),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1169,(R (R Z5211 u79 79) u96 96),Z1169,Z1169⟩,⟨(R u39 Z2039 39),Z6070,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2997 u126 126),(R Z7230 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z559 u79 79),Z4739,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1362,(R (R Z5322 u20 20) u112 112),Z1362,Z1362⟩,⟨(R Z2239 u99 99),(R Z6246 u88 88),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3339,(R Z7645 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u16 Z796 16),(R Z4931 u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1531 93),Z5591,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6520,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z295,Z3874,Z295,Z295⟩,⟨(R Z1041 u88 88),Z5089,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5942,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2731,Z6842,Z2731,Z2731⟩⟩,⟨⟨Z472,(R Z4261 u20 20),Z472,Z472⟩,⟨Z1209,(R (R Z5233 u79 79) u126 126),Z1209,Z1209⟩,⟨(R u109 Z2122 109),Z6108,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3081 124),(R Z7336 u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z575,(R Z4771 u79 79),Z575,Z575⟩,⟨Z1394,(R (R Z5358 u20 20) u112 112),Z1394,Z1394⟩,⟨(R u124 Z2271 124),Z6288,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3417,Z7705,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7825,(R u65 Z22 65)⟩,⟨Z611,(R Z4802 u96 96),Z611,Z611⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5426 u112 112),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z6392,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z184,Z3719,Z184,Z184⟩,⟨Z922,Z4985,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5667 u100 100) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6612,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z4052,Z353,Z353⟩,⟨Z1107,(R (R Z5147 u96 96) u127 127),Z1107,Z1107⟩,⟨Z1951,Z6000,Z1951,Z1951⟩,⟨(R u120 Z2867 120),Z7029,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z503,Z4336,Z503,Z503⟩,⟨Z1315,(R (R Z5268 u79 79) u100 100),Z1315,Z1315⟩,⟨Z2171,Z6156,Z2171,Z2171⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7516,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z696,(R Z4852 u96 96),Z696,Z696⟩,⟨(R u29 Z1477 29),(R Z5466 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z6440,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z249,Z3765,Z249,Z249⟩,⟨Z967,Z5022,Z967,Z967⟩,⟨(R u39 (R u35 Z1770 35) 39),(R Z5732 u96 96),(R u39 (R u35 Z1770 35) 39),(R u39 (R u35 Z1770 35) 39)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6658,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R u16 Z370 16),Z4132,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1146,(R (R Z5196 u20 20) u79 79),Z1146,Z1146⟩,⟨(R u39 (R u35 Z1983 35) 39),Z6038,(R u39 (R u35 Z1983 35) 39),(R u39 (R u35 Z1983 35) 39)⟩,⟨Z2942,(R Z7111 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z531,(R Z4556 u100 100),Z531,Z531⟩,⟨Z1347,(R (R Z5301 u79 79) u126 126),Z1347,Z1347⟩,⟨(R u35 Z2204 35),Z6210,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3319,Z7578,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3596,Z87,Z87⟩,⟨(R u16 Z783 16),(R Z4910 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1497 93),(R Z5533 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2442 16),(R Z6482 u88 88),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z281,Z3843,Z281,Z281⟩,⟨Z1023,(R (R Z5068 u79 79) u112 112),Z1023,Z1023⟩,⟨Z1830,(R Z5802 u112 112),Z1830,Z1830⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6696,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4214 u79 79) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1187,(R Z5216 u79 79),Z1187,Z1187⟩,⟨Z2048,Z6078,Z2048,Z2048⟩,⟨Z3017,Z7250,Z3017,Z3017⟩⟩,⟨⟨(R Z563 u79 79),Z4745,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1369,(R Z5334 u20 20),Z1369,Z1369⟩,⟨Z2243,Z6256,Z2243,Z2243⟩,⟨Z3355,(R Z7660 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u16 Z803 16),(R Z4937 u20 20),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u29 Z1554 29),(R Z5599 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6540,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z299,Z3878,Z299,Z299⟩,⟨(R u29 Z1051 29),(R Z5097 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,Z5960,Z1924,Z1924⟩,⟨(R Z2757 u56 56),Z6869,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z481,(R (R Z4272 u20 20) u96 96),Z481,Z481⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5240 u79 79),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2138,Z6116,Z2138,Z2138⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7347,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z579,(R Z4775 u79 79),Z579,Z579⟩,⟨Z1403,(R (R Z5367 u20 20) u96 96),Z1403,Z1403⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z6356 u88 88),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3430,Z7741,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,Z7846,(R u65 Z26 65)⟩,⟨(R Z616 u80 80),(R Z4815 u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1443 124),Z5436,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2326 109),Z6408,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z191 u100 100),Z3733,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z926,Z4996,Z926,Z926⟩,⟨Z1730,(R (R Z5701 u112 112) u127 127),Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z6620,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z357,Z4064,Z357,Z357⟩,⟨Z1116,(R (R Z5152 u100 100) u112 112),Z1116,Z1116⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,⟨(R u120 Z2872 120),Z7082,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z508,(R Z4428 u96 96),Z508,Z508⟩,⟨Z1321,(R (R (R Z5275 u79 79) u100 100) u126 126),Z1321,Z1321⟩,⟨Z2178,Z6180,Z2178,Z2178⟩,⟨(R Z3179 u64 64),Z7526,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z719 u80 80),(R (R Z4858 u96 96) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5476 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u112 112) u126 126),(R Z6454 u88 88),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩⟩,⟨⟨Z261,Z3774,Z261,Z261⟩,⟨Z971,(R (R Z5049 u112 112) u126 126),Z971,Z971⟩,⟨(R u35 (R Z1789 u33 33) 35),(R (R Z5738 u96 96) u112 112),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2603 113),Z6666,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,(R Z4150 u100 100),Z380,Z380⟩,⟨Z1154,(R (R Z5201 u20 20) u79 79),Z1154,Z1154⟩,⟨(R u39 (R u35 Z1994 35) 39),Z6050,(R u39 (R u35 Z1994 35) 39),(R u39 (R u35 Z1994 35) 39)⟩,⟨Z2965,Z7132,Z2965,Z2965⟩⟩,⟨⟨Z537,(R (R Z4572 u100 100) u112 112),Z537,Z537⟩,⟨Z1353,(R (R (R Z5312 u79 79) u126 126) u127 127),Z1353,Z1353⟩,⟨(R u35 Z2209 35),Z6220,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3324,Z7605,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u16 Z787 16),(R Z4922 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1501 29),(R (R Z5540 u96 96) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z6494,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z286,Z3854,Z286,Z286⟩,⟨Z1030,(R Z5074 u20 20),Z1030,Z1030⟩,⟨Z1834,(R (R Z5845 u112 112) u126 126),Z1834,Z1834⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6798,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4232 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1195 u88 88),(R Z5222 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨(R u124 Z3028 124),Z7275,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z567,Z4753,Z567,Z567⟩,⟨Z1380,(R (R Z5342 u20 20) u100 100),Z1380,Z1380⟩,⟨Z2249,Z6268,Z2249,Z2249⟩,⟨Z3372,(R Z7669 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3675,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4942 u20 20) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5610 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3882,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1076 93),(R Z5116 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1934,Z5968,Z1934,Z1934⟩,⟨(R u120 Z2773 120),Z6952,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z486,(R Z4292 u20 20),Z486,Z486⟩,⟨(R u29 Z1261 29),(R (R Z5247 u79 79) u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2146,(R Z6124 u88 88),Z2146,Z2146⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7370,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4782 u79 79) u126 126),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1409,(R (R Z5375 u20 20) u100 100),Z1409,Z1409⟩,⟨(R u45 Z2303 45),Z6364,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3462,Z7750,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,Z7798,(R u1 Z6 1)⟩,⟨Z595,(R Z4787 u20 20),Z595,Z595⟩,⟨Z1414,(R (R Z5398 u20 20) u112 112),Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z6376,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3688,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z904 u20 20),(R Z4956 u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1569 29),Z5618,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2529 49),Z6560,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z332,(R Z3910 u20 20),Z332,Z332⟩,⟨Z1095,(R Z5133 u112 112),Z1095,Z1095⟩,⟨Z1943,(R Z5982 u88 88),Z1943,Z1943⟩,⟨Z2802,Z6994,Z2802,Z2802⟩⟩,⟨⟨Z496,Z4314,Z496,Z496⟩,⟨(R u93 Z1293 93),(R (R (R Z5258 u79 79) u96 96) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z6140,Z2156,Z2156⟩,⟨(R u124 Z3094 124),Z7493,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4828 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1454 124),(R Z5455 u96 96),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2332 45),Z6424,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z218,Z3741,Z218,Z218⟩,⟨Z933,(R Z5006 u96 96),Z933,Z933⟩,⟨(R Z1737 u33 33),(R (R (R Z5715 u96 96) u100 100) u126 126),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2576 49),Z6634,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z362 16),Z4096,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1138,(R Z5173 u112 112),Z1138,Z1138⟩,⟨Z1972,Z6018,Z1972,Z1972⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7088,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z513,(R Z4532 u96 96),Z513,Z513⟩,⟨Z1329,(R (R Z5283 u79 79) u126 126),Z1329,Z1329⟩,⟨Z2185,Z6192,Z2185,Z2185⟩,⟨(R Z3232 u64 64),Z7543,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3581,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u16 Z730 16),(R Z4871 u112 112),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u93 Z1490 93),(R (R Z5501 u112 112) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6468 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z268,Z3799,Z268,Z268⟩,⟨Z984,(R Z5060 u79 79),Z984,Z984⟩,⟨(R u35 Z1823 35),(R (R (R Z5752 u96 96) u126 126) u127 127),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R Z2626 u99 99),Z6680,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4192 u20 20) u79 79),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1161,(R Z5208 u79 79),Z1161,Z1161⟩,⟨(R u39 Z2032 39),Z6060,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2986 124),Z7158,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z548,Z4733,Z548,Z548⟩,⟨Z1358,(R (R Z5317 u20 20) u100 100),Z1358,Z1358⟩,⟨(R Z2236 u99 99),Z6240,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3333,(R Z7633 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u16 Z793 16),(R (R Z4927 u79 79) u100 100),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1507 29),(R Z5572 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z6512,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,⟨(R Z1038 u88 88),(R Z5079 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1871,(R Z5907 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6833,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z466,(R Z4256 u20 20),Z466,Z466⟩,⟨Z1200,(R Z5228 u79 79),Z1200,Z1200⟩,⟨(R u109 Z2115 109),Z6102,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3051 u127 127),Z7313,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4768 u20 20) u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1388,(R (R Z5352 u20 20) u96 96),Z1388,Z1388⟩,⟨Z2260,Z6278,Z2260,Z2260⟩,⟨Z3382,Z7691,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z7810,(R u65 Z19 65)⟩,⟨Z605,(R (R Z4794 u20 20) u112 112),Z605,Z605⟩,⟨(R Z1434 u20 20),(R Z5420 u96 96),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2319 109),Z6384,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z178,Z3707,Z178,Z178⟩,⟨Z908,(R Z4974 u112 112),Z908,Z908⟩,⟨(R Z1628 u64 64),(R Z5656 u96 96),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2549 113),Z6606,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3996,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1101,(R Z5142 u96 96),Z1101,Z1101⟩,⟨Z1948,Z5990,Z1948,Z1948⟩,⟨(R u120 Z2817 120),Z7016,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z500,(R Z4330 u100 100),Z500,Z500⟩,⟨Z1309,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1309,Z1309⟩,⟨Z2161,Z6148,Z2161,Z2161⟩,⟨(R u124 Z3098 124),Z7512,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3538,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u16 Z682 16),(R Z4844 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1471 29),(R (R Z5462 u96 96) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2336 45),Z6432,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z959 u20 20),(R Z5014 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1761 u100 100),(R (R Z5720 u96 96) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2586 49),Z6648,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4124 u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1143 u88 88),(R (R Z5186 u112 112) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,Z6030,Z1976,Z1976⟩,⟨(R u49 Z2901 49),Z7093,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z522,(R (R Z4548 u96 96) u126 126),Z522,Z522⟩,⟨Z1335,(R (R Z5296 u79 79) u126 126),Z1335,Z1335⟩,⟨Z2189,Z6204,Z2189,Z2189⟩,⟨Z3237,Z7552,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u16 Z780 16),(R (R Z4897 u112 112) u127 127),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1494 93),(R Z5521 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6476 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z275,Z3816,Z275,Z275⟩,⟨Z1017,(R Z5064 u79 79),Z1017,Z1017⟩,⟨(R u35 Z1827 35),(R (R (R Z5781 u100 100) u112 112) u126 126),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6684,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4209 u79 79) u96 96),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1170,(R (R Z5212 u79 79) u100 100),Z1170,Z1170⟩,⟨Z2041,Z6072,Z2041,Z2041⟩,⟨Z2999,(R Z7235 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z560 u79 79),(R Z4740 u96 96),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1364,(R Z5328 u20 20),Z1364,Z1364⟩,⟨(R Z2240 u99 99),(R Z6248 u88 88),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3351,(R Z7646 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u16 Z797 16),(R (R Z4932 u79 79) u112 112),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1532 93),Z5592,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z6524,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨Z1042,(R Z5091 u96 96),Z1042,Z1042⟩,⟨(R u109 Z1905 109),Z5954,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6856,Z2734,Z2734⟩⟩,⟨⟨Z475,(R Z4262 u20 20),Z475,Z475⟩,⟨Z1215,(R (R Z5236 u79 79) u96 96),Z1215,Z1215⟩,⟨(R u109 Z2128 109),Z6113,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3082 124),(R Z7337 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4772 u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1395,(R (R (R Z5363 u20 20) u96 96) u100 100),Z1395,Z1395⟩,⟨Z2272,Z6350,Z2272,Z2272⟩,⟨Z3422,Z7714,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z7828,(R u65 Z23 65)⟩,⟨(R Z612 u80 80),(R Z4803 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5432 u96 96),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z6396,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z188,Z3722,Z188,Z188⟩,⟨Z923,(R Z4986 u112 112),Z923,Z923⟩,⟨Z1712,(R Z5675 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6614,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,(R Z4054 u79 79),Z354,Z354⟩,⟨Z1108,(R Z5148 u100 100),Z1108,Z1108⟩,⟨Z1954,Z6002,Z1954,Z1954⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7039,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z504,(R Z4350 u112 112),Z504,Z504⟩,⟨Z1316,(R (R Z5270 u79 79) u100 100),Z1316,Z1316⟩,⟨Z2175,Z6164,Z2175,Z2175⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7523,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z714,(R Z4853 u96 96),Z714,Z714⟩,⟨(R u29 Z1480 29),(R (R Z5468 u100 100) u112 112),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2360 109),Z6444,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z255,Z3767,Z255,Z255⟩,⟨Z968,(R Z5024 u112 112),Z968,Z968⟩,⟨(R u39 (R u35 Z1771 35) 39),(R (R Z5733 u96 96) u112 112),(R u39 (R u35 Z1771 35) 39),(R u39 (R u35 Z1771 35) 39)⟩,⟨(R u49 Z2590 49),Z6660,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z371 16),Z4136,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1147 u88 88),(R (R (R Z5197 u20 20) u79 79) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 (R u35 Z1984 35) 39),Z6040,(R u39 (R u35 Z1984 35) 39),(R u39 (R u35 Z1984 35) 39)⟩,⟨Z2946,Z7118,Z2946,Z2946⟩⟩,⟨⟨Z533,(R Z4568 u100 100),Z533,Z533⟩,⟨Z1348,(R (R Z5302 u79 79) u127 127),Z1348,Z1348⟩,⟨Z2205,Z6212,Z2205,Z2205⟩,⟨Z3320,Z7590,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨(R u16 Z784 16),Z4912,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1498 93),(R Z5535 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u16 Z2453 16),(R Z6484 u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z282,Z3848,Z282,Z282⟩,⟨Z1024,(R (R Z5071 u79 79) u126 126),Z1024,Z1024⟩,⟨Z1831,(R (R Z5809 u112 112) u126 126),Z1831,Z1831⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6704,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4216 u79 79) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1192,(R (R Z5217 u79 79) u112 112),Z1192,Z1192⟩,⟨(R Z2056 u56 56),Z6080,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3018,Z7251,Z3018,Z3018⟩⟩,⟨⟨(R Z564 u79 79),(R Z4746 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1370,(R (R Z5335 u20 20) u112 112),Z1370,Z1370⟩,⟨Z2244,Z6262,Z2244,Z2244⟩,⟨Z3357,(R Z7662 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4938 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5603 u96 96) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),Z6542,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R u29 Z1062 29),(R Z5104 u96 96),(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1925,Z5962,Z1925,Z1925⟩,⟨(R u120 Z2763 120),Z6876,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z482,(R (R Z4274 u20 20) u100 100),Z482,Z482⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5242 u79 79) u112 112),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2139,Z6118,Z2139,Z2139⟩,⟨(R u124 Z3086 124),Z7355,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z580,(R Z4777 u79 79),Z580,Z580⟩,⟨Z1406,(R (R (R Z5368 u20 20) u96 96) u112 112),Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z6358,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3452,Z7742,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z617 u80 80),(R Z4816 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,(R Z5438 u112 112),Z1447,Z1447⟩,⟨(R u109 Z2328 109),Z6410,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z192 u100 100),Z3735,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z927,(R Z4997 u112 112),Z927,Z927⟩,⟨(R Z1733 u33 33),(R (R Z5708 u96 96) u100 100),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2557 113),Z6622,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4078 u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1117,(R (R Z5156 u100 100) u127 127),Z1117,Z1117⟩,⟨Z1966,Z6010,Z1966,Z1966⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z7083 u88 88),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z509,(R (R Z4514 u96 96) u100 100),Z509,Z509⟩,⟨Z1322,(R (R (R Z5276 u79 79) u100 100) u127 127),Z1322,Z1322⟩,⟨Z2180,Z6182,Z2180,Z2180⟩,⟨(R Z3180 u64 64),Z7539,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z720 u80 80),(R Z4859 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5479 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R Z6456 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z262,Z3793,Z262,Z262⟩,⟨Z972,(R (R Z5050 u112 112) u127 127),Z972,Z972⟩,⟨(R u35 Z1819 35),(R (R Z5741 u96 96) u126 126),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2605 113),Z6668,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z383,Z4156,Z383,Z383⟩,⟨Z1155,(R (R Z5202 u20 20) u79 79),Z1155,Z1155⟩,⟨(R u39 (R u35 Z1996 35) 39),Z6052,(R u39 (R u35 Z1996 35) 39),(R u39 (R u35 Z1996 35) 39)⟩,⟨(R Z2967 u60 60),Z7145,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z541,Z4596,Z541,Z541⟩,⟨Z1354,(R Z5313 u20 20),Z1354,Z1354⟩,⟨Z2212,Z6222,Z2212,Z2212⟩,⟨Z3325,Z7612,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3620,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u16 Z789 16),(R Z4923 u79 79),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1502 29),(R (R Z5541 u96 96) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),Z6496,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z287,Z3855,Z287,Z287⟩,⟨Z1031,(R Z5075 u20 20),Z1031,Z1031⟩,⟨Z1835,(R (R Z5846 u112 112) u127 127),Z1835,Z1835⟩,⟨(R u120 Z2667 120),(R Z6819 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z455,(R (R Z4234 u79 79) u112 112),Z455,Z455⟩,⟨(R Z1196 u88 88),(R Z5223 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),Z6088,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3029 124),Z7278,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z568,Z4754,Z568,Z568⟩,⟨Z1381,(R Z5343 u20 20),Z1381,Z1381⟩,⟨Z2251,Z6270,Z2251,Z2251⟩,⟨Z3373,(R Z7673 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z163,Z3677,Z163,Z163⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4945 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5611 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z6550,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z318 39),Z3883,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1077 93),(R Z5117 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1935,Z5974,Z1935,Z1935⟩,⟨(R u120 Z2776 120),(R Z6974 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z488,(R (R Z4294 u20 20) u112 112),Z488,Z488⟩,⟨(R u93 Z1281 93),(R Z5249 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,Z6128,Z2150,Z2150⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7371,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4783 u79 79) u127 127),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1410,(R (R Z5376 u20 20) u100 100),Z1410,Z1410⟩,⟨(R u45 Z2306 45),Z6369,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3463,Z7752,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3470,Z7799,(R u1 Z8 1)⟩,⟨Z599,(R (R Z4788 u20 20) u96 96),Z599,Z599⟩,⟨Z1416,(R (R Z5403 u20 20) u112 112),Z1416,Z1416⟩,⟨(R u109 Z2316 109),Z6378,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z172,Z3691,Z172,Z172⟩,⟨(R Z905 u20 20),Z4957,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5620 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z6564,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z347 u79 79),(R Z3984 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1096,(R (R Z5138 u96 96) u100 100),Z1096,Z1096⟩,⟨Z1945,(R Z5984 u88 88),Z1945,Z1945⟩,⟨(R u39 Z2804 39),Z6995,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z497,Z4316,Z497,Z497⟩,⟨(R u93 Z1299 93),(R (R Z5259 u79 79) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z6142,Z2157,Z2157⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7494,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4833 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1455 124),(R Z5457 u96 96),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2333 45),Z6426,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z934,(R (R Z5007 u96 96) u112 112),Z934,Z934⟩,⟨Z1756,(R (R (R Z5716 u96 96) u100 100) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2577 49),Z6636,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z363,(R Z4101 u112 112),Z363,Z363⟩,⟨Z1139,(R Z5176 u126 126),Z1139,Z1139⟩,⟨Z1973,Z6020,Z1973,Z1973⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7089,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z517,(R (R Z4533 u96 96) u112 112),Z517,Z517⟩,⟨Z1330,(R (R Z5284 u79 79) u127 127),Z1330,Z1330⟩,⟨Z2186,Z6194,Z2186,Z2186⟩,⟨(R Z3233 u64 64),Z7544,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3582,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z750,(R Z4884 u112 112),Z750,Z750⟩,⟨(R u93 Z1491 93),(R (R Z5502 u112 112) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2394 45),(R Z6470 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z269,Z3800,Z269,Z269⟩,⟨Z985,(R Z5061 u79 79),Z985,Z985⟩,⟨(R u35 Z1824 35),(R (R Z5756 u100 100) u112 112),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2628,Z6681,Z2628,Z2628⟩⟩,⟨⟨(R Z402 u88 88),(R Z4194 u79 79),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1165,(R Z5209 u79 79),Z1165,Z1165⟩,⟨(R u39 Z2034 39),Z6062,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2987 124),Z7165,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z554,(R Z4734 u79 79),Z554,Z554⟩,⟨Z1359,(R Z5318 u20 20),Z1359,Z1359⟩,⟨(R Z2237 u99 99),Z6242,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3335,(R Z7635 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3639,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u16 Z794 16),(R Z4928 u79 79),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1509 29),(R (R Z5579 u112 112) u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6514,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,⟨Z1039,(R (R Z5083 u20 20) u112 112),Z1039,Z1039⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5935,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),Z6840,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z469,(R Z4258 u20 20),Z469,Z469⟩,⟨Z1203,(R Z5229 u79 79),Z1203,Z1203⟩,⟨(R u109 Z2116 109),Z6104,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7333 u88 88),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z573,(R Z4769 u79 79),Z573,Z573⟩,⟨Z1391,(R (R Z5353 u20 20) u100 100),Z1391,Z1391⟩,⟨(R Z2266 u60 60),Z6280,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3385,Z7692,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z7818,(R u65 Z20 65)⟩,⟨Z606,Z4799,Z606,Z606⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5421 u100 100),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2320 109),Z6386,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z179,Z3708,Z179,Z179⟩,⟨Z920,(R Z4980 u96 96),Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5658 u96 96) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6608,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4008 u96 96),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1102,(R (R Z5143 u96 96) u112 112),Z1102,Z1102⟩,⟨Z1949,Z5992,Z1949,Z1949⟩,⟨(R u120 Z2820 120),Z7017,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z501,(R Z4332 u100 100),Z501,Z501⟩,⟨Z1310,(R (R (R Z5266 u79 79) u96 96) u126 126),Z1310,Z1310⟩,⟨Z2162,Z6150,Z2162,Z2162⟩,⟨(R u124 Z3102 124),Z7514,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 Z685 16),(R (R Z4849 u96 96) u100 100),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u29 Z1473 29),(R (R Z5463 u96 96) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6434,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨(R Z960 u20 20),(R Z5015 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1762 u100 100),(R (R Z5723 u96 96) u126 126),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6654,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4128 u20 20),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1144 u88 88),(R (R Z5193 u20 20) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 (R u35 Z1978 35) 39),Z6034,(R u39 (R u35 Z1978 35) 39),(R u39 (R u35 Z1978 35) 39)⟩,⟨(R u113 Z2921 113),Z7100,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,(R Z4553 u100 100),Z524,Z524⟩,⟨Z1341,(R (R Z5297 u79 79) u127 127),Z1341,Z1341⟩,⟨(R u35 Z2197 35),Z6206,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3317,Z7559,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u16 Z781 16),(R Z4904 u79 79),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1495 93),Z5526,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),(R Z6478 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z276,Z3823,Z276,Z276⟩,⟨Z1018,(R Z5066 u79 79),Z1018,Z1018⟩,⟨(R u35 Z1828 35),(R (R (R Z5782 u100 100) u112 112) u127 127),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6690,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z406,(R (R Z4210 u79 79) u96 96),Z406,Z406⟩,⟨Z1172,(R Z5213 u79 79),Z1172,Z1172⟩,⟨Z2043,Z6074,Z2043,Z2043⟩,⟨Z3012,Z7242,Z3012,Z3012⟩⟩,⟨⟨(R Z561 u79 79),(R Z4741 u100 100),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1367,(R (R Z5329 u20 20) u96 96),Z1367,Z1367⟩,⟨(R Z2241 u99 99),Z6252,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3352,(R Z7647 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u16 Z798 16),(R (R Z4935 u79 79) u126 126),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u93 Z1534 93),(R Z5593 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),Z6528,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z297,Z3876,Z297,Z297⟩,⟨(R u29 Z1044 29),(R Z5092 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z5956,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,Z6857,Z2742,Z2742⟩⟩,⟨⟨Z478,(R Z4266 u20 20),Z478,Z478⟩,⟨(R Z1222 u20 20),(R (R Z5237 u79 79) u100 100),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2133,Z6114,Z2133,Z2133⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7345,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4773 u79 79) u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1396,(R (R Z5364 u20 20) u96 96),Z1396,Z1396⟩,⟨(R u124 Z2278 124),Z6352,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3424,Z7718,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7835,(R u65 Z24 65)⟩,⟨(R Z613 u80 80),Z4804,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1441,(R Z5433 u100 100),Z1441,Z1441⟩,⟨(R u109 Z2324 109),(R Z6402 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z189 u100 100),Z3725,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z924,(R Z4991 u96 96),Z924,Z924⟩,⟨Z1723,(R Z5693 u112 112),Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z6616,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4056 u79 79),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1111,(R Z5150 u100 100),Z1111,Z1111⟩,⟨Z1961,Z6004,Z1961,Z1961⟩,⟨(R u120 Z2869 120),Z7042,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z506,(R Z4384 u100 100),Z506,Z506⟩,⟨Z1317,(R (R Z5271 u79 79) u100 100),Z1317,Z1317⟩,⟨Z2176,Z6172,Z2176,Z2176⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7524,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z715,(R (R Z4854 u96 96) u112 112),Z715,Z715⟩,⟨(R u29 Z1483 29),(R (R Z5472 u100 100) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),(R Z6450 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z256,Z3771,Z256,Z256⟩,⟨Z969,(R Z5037 u112 112),Z969,Z969⟩,⟨(R u39 (R u35 Z1772 35) 39),(R (R Z5736 u96 96) u126 126),(R u39 (R u35 Z1772 35) 39),(R u39 (R u35 Z1772 35) 39)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6662,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z372,(R Z4145 u96 96),Z372,Z372⟩,⟨Z1148,(R (R (R Z5198 u20 20) u79 79) u100 100),Z1148,Z1148⟩,⟨(R u39 Z1987 39),Z6046,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2953,Z7130,Z2953,Z2953⟩⟩,⟨⟨Z534,(R (R Z4569 u100 100) u112 112),Z534,Z534⟩,⟨Z1349,(R (R (R Z5305 u79 79) u112 112) u126 126),Z1349,Z1349⟩,⟨(R u35 Z2206 35),Z6214,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3321,Z7591,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u16 Z785 16),(R Z4916 u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1499 93),(R Z5536 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2456 u64 64),(R Z6486 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z284,Z3849,Z284,Z284⟩,⟨Z1025,(R (R Z5072 u79 79) u127 127),Z1025,Z1025⟩,⟨Z1832,(R (R Z5810 u112 112) u127 127),Z1832,Z1832⟩,⟨(R u120 Z2661 120),(R Z6719 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4220 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1193,(R (R Z5220 u79 79) u126 126),Z1193,Z1193⟩,⟨(R u120 Z2072 120),Z6082,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3021 u60 60),Z7252,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z565,(R Z4751 u79 79),Z565,Z565⟩,⟨Z1374,(R Z5340 u20 20),Z1374,Z1374⟩,⟨Z2246,Z6264,Z2246,Z2246⟩,⟨Z3359,(R Z7667 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3672,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4939 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5607 u96 96) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,Z6544,Z2522,Z2522⟩⟩,⟨⟨Z308,Z3880,Z308,Z308⟩,⟨Z1065,(R Z5105 u100 100),Z1065,Z1065⟩,⟨Z1930,Z5964,Z1930,Z1930⟩,⟨(R u120 Z2764 120),Z6887,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z483,(R (R Z4276 u20 20) u100 100),Z483,Z483⟩,⟨Z1254,(R (R Z5245 u79 79) u126 126),Z1254,Z1254⟩,⟨Z2144,Z6120,Z2144,Z2144⟩,⟨(R u124 Z3087 124),Z7356,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z581,(R Z4778 u79 79),Z581,Z581⟩,⟨Z1407,(R (R (R Z5371 u20 20) u96 96) u126 126),Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z6360,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3456,Z7748,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z618,Z4820,Z618,Z618⟩,⟨(R u124 Z1448 124),(R Z5443 u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2329,Z6412,Z2329,Z2329⟩⟩,⟨⟨(R Z193 u100 100),Z3737,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z930,(R (R Z5002 u96 96) u100 100),Z930,Z930⟩,⟨(R Z1734 u33 33),(R (R Z5710 u96 96) u100 100),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2558 113),Z6624,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z359,(R Z4080 u96 96),Z359,Z359⟩,⟨Z1119,Z5158,Z1119,Z1119⟩,⟨Z1967,Z6012,Z1967,Z1967⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7084,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z510,(R (R Z4516 u96 96) u100 100),Z510,Z510⟩,⟨Z1323,(R Z5278 u79 79),Z1323,Z1323⟩,⟨Z2182,Z6184,Z2182,Z2182⟩,⟨(R Z3181 u64 64),Z7540,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z721 u80 80),(R Z4862 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5480 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6462 u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z263,Z3794,Z263,Z263⟩,⟨Z979,(R (R Z5057 u20 20) u79 79),Z979,Z979⟩,⟨(R u35 Z1820 35),(R (R Z5742 u96 96) u127 127),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2612 113),Z6674,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z386,(R Z4170 u112 112),Z386,Z386⟩,⟨Z1156,(R (R (R Z5203 u20 20) u79 79) u112 112),Z1156,Z1156⟩,⟨(R u39 Z2001 39),(R Z6054 u88 88),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2970 u60 60),Z7146,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z542,Z4652,Z542,Z542⟩,⟨Z1355,(R Z5314 u20 20),Z1355,Z1355⟩,⟨Z2219,Z6224,Z2219,Z2219⟩,⟨Z3326,Z7614,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u16 Z790 16),(R Z4924 u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1504 29),(R (R Z5546 u100 100) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2498 49),Z6502,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z288,Z3856,Z288,Z288⟩,⟨Z1035,(R Z5076 u20 20),Z1035,Z1035⟩,⟨Z1836,(R (R Z5856 u112 112) u127 127),Z1836,Z1836⟩,⟨(R u124 Z2669 124),(R Z6821 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z459,(R (R Z4236 u79 79) u112 112),Z459,Z459⟩,⟨(R Z1197 u88 88),(R (R Z5224 u79 79) u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2090 45),Z6090,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3033 124),Z7284,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z569,(R Z4757 u96 96),Z569,Z569⟩,⟨Z1382,(R (R Z5347 u20 20) u112 112),Z1382,Z1382⟩,⟨Z2253,Z6272,Z2253,Z2253⟩,⟨Z3375,(R Z7680 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3680,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4946 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z5612 u100 100) u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),Z6552,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3884,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1082 93),(R Z5122 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,Z5976,Z1936,Z1936⟩,⟨(R Z2785 u126 126),(R Z6975 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z489,(R (R Z4296 u20 20) u112 112),Z489,Z489⟩,⟨(R u93 Z1286 93),(R Z5251 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z6130,Z2151,Z2151⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7377,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z585,(R Z4784 u20 20),Z585,Z585⟩,⟨Z1411,(R (R (R Z5377 u20 20) u100 100) u112 112),Z1411,Z1411⟩,⟨(R u45 Z2312 45),Z6370,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3464,Z7754,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33858 ok33858)
