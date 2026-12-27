import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528440295513) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 1966192) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 9150666024534118629430) (lf 57729796874309) (lf 57729796874309)) (node (lf 12986944728738600517712) (lf 8707908128071660404772) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740205152083120300036) (lf 3211535) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 130306960629901) (lf 7305739390291907379208) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577781927) (lf 130856380121176) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 3440975) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558569) (lf 117659287601196) (lf 35737953558569) (lf 35737953558569)) (node (lf 1744981) (lf 127552744914956) (lf 1744981) (lf 1744981)) (node (lf 139104127590573) (lf 114362497499206) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15101075601) (lf 3473791) (lf 15101075601) (lf 15101075601)) (node (lf 12953575583) (lf 9298113863140357341214) (lf 12953575583) (lf 12953575583)) (node (lf 53332287332425) (lf 8707800032884510294036) (lf 53332287332425) (lf 53332287332425)) (lf 68727329169461))) (node (node (node (lf 2483134469) (lf 136905775325369) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 138549069316126) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 9372063014101892137072) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892581) (lf 7674728331454972461094) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3178789) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 131954281152576) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407054862) (lf 8707754990291166740488) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 136904835915945) (lf 7969876246530466807864) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 3391835) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184565) (lf 131954281152576) (lf 136902151184565) (lf 136902151184565)) (node (lf 119311307415701) (lf 134149948997646) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523735087) (lf 118761215164496) (lf 8523735087) (lf 8523735087))) (node (node (lf 99517145063557) (lf 131951059927056) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575609) (lf 8855337967672552390696) (lf 12953575609) (lf 12953575609)) (node (lf 1008925627905638600) (lf 134150485868566) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 136905641074869))) (node (node (node (lf 1105927) (lf 139104597409980) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 95669054717996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443769480) (lf 81372987424776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564517) (lf 127555697705016) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 3522863) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508503) (lf 139651667968076) (lf 65424767508503) (lf 65424767508503)) (node (lf 62127843418129) (lf 127552476479496) (lf 62127843418129) (lf 62127843418129)) (node (lf 9150666052579047833768) (lf 129754720993336) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1237015) (lf 3309929) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 138552827412566) (lf 1548459) (lf 1548459)) (node (lf 65426781003799) (lf 108861181181966) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129856913489) (lf 130856380121176) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10847144912193109417990) (lf 9371657637358869921808) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377247941) (lf 7527136367765052981292) (lf 125908377247941) (lf 125908377247941)) (node (lf 122060556353738) (lf 114359276273686) (lf 122060556353738) (lf 122060556353738)) (lf 66528440148023))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 109962840309806) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 6789149491433807593480) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047274567) (lf 118760544075846) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387275) (lf 3440961) (lf 96216999387275) (lf 96216999387275)) (node (lf 100617327796375) (lf 139654889193596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229187940496) (lf 101164465455116) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68726792429645) (lf 8560262135479863541828) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 963870385950048390) (lf 3424633) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 8855220868584682405918) (lf 16980091061) (lf 16980091061)) (node (lf 135804653068487) (lf 101165002326036) (lf 135804653068487) (lf 135804653068487)) (lf 1990771)) (node (node (lf 31338833174565) (lf 9298113855443775946768) (lf 31338833174565) (lf 31338833174565)) (node (lf 117661167575174) (lf 9150666020136072118318) (lf 117661167575174) (lf 117661167575174)) (node (lf 8523620447) (lf 1343524) (lf 8523620447) (lf 8523620447)) (lf 140204310421687)))) (node (node (node (node (lf 1106053) (lf 66528306077753) (lf 1106053) (lf 1106053)) (node (lf 828755251310133384) (lf 92369580261406) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 8855355995265201438784) (lf 57729259970569) (lf 57729259970569)) (node (lf 1585320401457315920) (lf 134151425392676) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92918464454789) (lf 3522833) (lf 92918464454789) (lf 92918464454789)) (node (lf 64324987297813) (lf 112162400469046) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 101164197019656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454243913) (lf 129757942218856) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731956877) (lf 3342673) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023605) (lf 139649520484396) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327135043605) (lf 82472901722126) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007368016167084) (lf 118760544075846) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 15033958544) (lf 86871082516496) (lf 15033958544) (lf 15033958544)) (node (lf 17114325175) (lf 9372026940224896368670) (lf 17114325175) (lf 17114325175)) (node (lf 12691900407449987498068) (lf 127553281785876) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 112434676557187076642734132))) (node (node (node (lf 4630814725) (lf 136904835801273) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 98967321215016) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 76974940848136) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990887) (lf 114360350015526) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3309861) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 112163608428616) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965261) (lf 7969930263337716285448) (lf 7583965261) (lf 7583965261)) (node (lf 132506789388457) (lf 8781541992974418231352) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 945853788350218387) (lf 3408225) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1116998273120780468) (lf 131954818023496) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9003002018649834406084) (lf 7674674275065304383502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192058031) (lf 127557308317776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 125905692565637) (lf 86871082516496) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 8855401018067335692328) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117015867454554312) (lf 7969822184643240591382) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 134705544077493))) (node (node (node (lf 4764803079) (lf 2089087) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 109962706092076) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 8559964864919107715080) (lf 15772262603) (lf 15772262603)) (node (lf 15638241477) (lf 135252279214136) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401546) (lf 3424567) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407855654) (lf 138552693194836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 101553901350691461164236816) (lf 130851011411976) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906726091) (lf 7674737355146901635140) (lf 15906726091) (lf 15906726091))) (node (node (lf 10256777044238822162438) (lf 3408241) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 104466222563498) (lf 138554572243056) (lf 104466222563498) (lf 104466222563498)) (node (lf 103367511432038939215151126) (lf 9076734911060837531662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792662138960) (lf 129757942218856) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 100616656707719) (lf 9371729694952907980816) (lf 100616656707719) (lf 100616656707719)) (node (lf 954875284611965060) (lf 8855392013067104190508) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8389369941) (lf 91270471270436) (lf 8389369941) (lf 8389369941)) (lf 113038991888536552793096246))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 131953073193006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 91268592222216) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927719) (lf 134153707094086) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 3547567) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505322663) (lf 131951999451166) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855446076609772716176) (lf 118756651761676) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057873101) (lf 8707908145663846449220) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1288081172555022350) (lf 3219847) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362592311) (lf 7822230222052832739358) (lf 4362592311) (lf 4362592311)) (node (lf 8191327264458147414166) (lf 129752305074196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16443662515)) (node (node (lf 57728185999399) (lf 1294366) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 9297978767246163886132) (lf 1646665) (lf 1646665)) (node (lf 6376054815) (lf 9002839860469435924516) (lf 6376054815) (lf 6376054815)) (lf 140204310192311)))) (node (node (node (node (lf 1204359) (lf 13872496543863466164280) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468488) (lf 100066161770526) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745161) (lf 9298113888429124780108) (lf 57730333745161) (lf 57730333745161)) (node (lf 15101305049) (lf 114360350015526) (lf 15101305049) (lf 15101305049))) (node (node (lf 756683911430455428) (lf 3211543) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716973740181) (lf 136351656640566) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436399631) (lf 8560172030501967134728) (lf 5436399631) (lf 5436399631)) (node (lf 108807751488355205487820872) (lf 130857722298476) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 114908697043081) (lf 3424599) (lf 114908697043081) (lf 114908697043081)) (node (lf 11511308769138242388008) (lf 116560447045686) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 134704738771155) (lf 101164599672846) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298240007367613317292) (lf 127556637229126) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 55528894341157) (lf 98965710602256) (lf 55528894341157) (lf 55528894341157)) (node (lf 9371810785588483047582) (lf 7895981175048344272936) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 136903762043093) (lf 90170020102166) (lf 136903762043093) (lf 136903762043093)) (lf 139104664576213))) (node (node (node (lf 13221568645) (lf 9187586568371679461560) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 112161460944936) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 7674485120582419595272) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 127554489745446) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740152582149) (lf 3260711) (lf 24740152582149) (lf 24740152582149)) (node (lf 9002857885867424759956) (lf 136352864600136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436416017) (lf 9076734907762302648328) (lf 5436416017) (lf 5436416017)) (node (lf 136905372803273) (lf 9076734934150581715000) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182981059645083369476) (lf 3514795) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516157) (lf 131955086458956) (lf 516157) (lf 516157)) (node (lf 9003002017000365523092) (lf 7674728318260832927758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374758) (lf 130855843250256) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1026915284316102788) (lf 116557896908816) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11953868503918762827780) (lf 9372026945722454507560) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 680011) (lf 7674728322658879438870) (lf 680011) (lf 680011)) (lf 9150688575524852891828))) (node (node (node (lf 2617434119) (lf 14093884494345342271550) (lf 2617434119) (lf 2617434119)) (node (lf 11142328842320922066958) (lf 123156845821996) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162635) (lf 90169080578056) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676901) (lf 118760409858116) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204107) (lf 3359035) (lf 17043571204107) (lf 17043571204107)) (node (lf 101717107957927) (lf 138552827412566) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353741) (lf 78074720927756) (lf 132506252353741) (lf 132506252353741)) (node (lf 15772246187) (lf 9076689904751377694788) (lf 15772246187) (lf 15772246187))) (node (node (lf 118209782145171) (lf 3195253) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 139654889193596) (lf 8389140541) (lf 8389140541)) (node (lf 122610110881991) (lf 118756785979406) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192074449) (lf 134155988795496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 127005338427527) (lf 7822239221555506102288) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 9150395804158429397038) (lf 1630279) (lf 1630279)) (node (lf 16980386013) (lf 91270471270436) (lf 16980386013) (lf 16980386013)) (lf 136905775538359))) (node (node (node (lf 40133315338247) (lf 3547567) (lf 40133315338247) (lf 40133315338247)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 114358336749576) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040927463) (lf 127557308317776) (lf 16040927463) (lf 16040927463))) (node (node (lf 783705509597364358) (lf 3260741) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651925142) (lf 123156577386536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12470512451469814947858) (lf 101164465455116) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 130307900154029) (lf 129755526299716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546511) (lf 3441021) (lf 10671546511) (lf 10671546511)) (node (lf 4228309039) (lf 7084369466302363254814) (lf 4228309039) (lf 4228309039)) (node (lf 9076798001593970114710) (lf 8707691946493453205524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1108019665060905138)) (node (node (lf 57727112224777) (lf 1474612) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 7822338320538517733428) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321431) (lf 8560172045895129923620) (lf 15101321431) (lf 15101321431)) (lf 9372063017957968232630)))) (node (node (node (node (lf 872488965) (lf 136905775554793) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 116558836432926) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 9150666042126304673878) (lf 110514274869385) (lf 110514274869385)) (node (lf 843877) (lf 130853024677926) (lf 843877) (lf 843877))) (node (node (lf 900812294115631238) (lf 3440927) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 134702322573461) (lf 112163071557696) (lf 134702322573461) (lf 134702322573461)) (node (lf 7449698319) (lf 107761266884616) (lf 7449698319) (lf 7449698319)) (node (lf 136905372803303) (lf 1998964) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1204243) (lf 3211609) (lf 1204243) (lf 1204243)) (node (lf 106115288719529) (lf 139650191573046) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510599237829) (lf 118756785979406) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826572574767) (lf 135253218738246) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10773348927599370608644) (lf 112159850332176) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1441187619047702584) (lf 9297969753449839362088) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709622493385) (lf 108861718052886) (lf 123709622493385) (lf 123709622493385)) (lf 139104933028053))) (node (node (node (lf 11074183301) (lf 1711436585662906428) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 131952670539816) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 78074452492296) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852630117) (lf 107764488110136) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 3457325) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 118756383326216) (lf 53331750395977) (lf 53331750395977)) (node (lf 9150666052579048063176) (lf 9076770962947600744504) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 116558232961156) (lf 3309923) (lf 116558232961156) (lf 116558232961156)) (node (lf 417835) (lf 136353669906516) (lf 417835) (lf 417835)) (node (lf 65426915254343) (lf 7674737325460087685134) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144045712696983726) (lf 9003056061838852423768) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30239724216359) (lf 139647641436176) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 7527082324569524437036) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810635) (lf 8560181045397803286550) (lf 1810635) (lf 1810635)) (lf 69827109511283))) (node (node (node (lf 10134560903) (lf 140204243271870) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 139649520484396) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 8707601867903835865096) (lf 59928820162573) (lf 59928820162573)) (node (lf 9003074085041038983332) (lf 134153572876356) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2080497675) (lf 3522875) (lf 2080497675) (lf 2080497675)) (node (lf 135802505339063) (lf 138554572243056) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085524113) (lf 90169349013516) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722662957) (lf 8707800059272789360708) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 118209782145159) (lf 3211639) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 8855193846986918133790) (lf 12953559221) (lf 12953559221)) (node (lf 135804250415255) (lf 135249460641806) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587536) (lf 135255768875116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1035923583082487942) (lf 7527172381168909221904) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118210990497927) (lf 9150539919346505515054) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135030266232471756) (lf 127554355527716) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 136905775440087))) (node (node (node (lf 9740205138888510980100) (lf 3227913) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 116560312827956) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 130851011411976) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577847527) (lf 135253889826896) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 139649252048936) (lf 1515577) (lf 1515577)) (node (lf 16309215443) (lf 7969930265536739541004) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091597) (lf 8560226107782356140102) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 999903581552427150) (lf 3359103) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341871) (lf 9297978755151535980574) (lf 8523341871) (lf 8523341871)) (node (lf 66526426882133) (lf 7674737328758622568468) (lf 66526426882133) (lf 66526426882133)) (lf 68727597867093)) (node (node (lf 128104447402149) (lf 1671244) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745223) (lf 8265105215404137693238) (lf 57730333745223) (lf 57730333745223)) (node (lf 14967038111) (lf 108862657576996) (lf 14967038111) (lf 14967038111)) (lf 2039929))))) (node (node (node (node (node (lf 155653) (lf 66528440295481) (lf 155653) (lf 155653)) (node (lf 128105521160357) (lf 2031736) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 9372026953419035902006) (lf 44535120437257) (lf 44535120437257)) (node (lf 12986944728738600517712) (lf 127554355527716) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92918464454791) (lf 3244303) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339638464533) (lf 139650057355316) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 7674674271766769500168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 134154915053656) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023080250851340) (lf 3457359) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 66524816023607) (lf 131952938975276) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327403610181) (lf 129751768203276) (lf 64327403610181) (lf 64327403610181)) (node (lf 130307497500845) (lf 8560262136579375169606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12886196368) (lf 3506559) (lf 12886196368) (lf 12886196368)) (node (lf 17114341567) (lf 9371909846634584522782) (lf 17114341567) (lf 17114341567)) (node (lf 66526963769429) (lf 114359142055956) (lf 66526963769429) (lf 66526963769429)) (lf 112434676557187077582389300))) (node (node (node (lf 4630618117) (lf 136905641238745) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981860438154) (lf 139648580960286) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119310502125705) (lf 9372081028500401651824) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925349) (lf 107763280150566) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3195173) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 136352327729216) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879407022094) (lf 9002902895471056437256) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 128108608430249) (lf 107764488110136) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013723795) (lf 3490139) (lf 12013723795) (lf 12013723795)) (node (lf 136901614280873) (lf 136352327729216) (lf 136901614280873) (lf 136901614280873)) (node (lf 134705007206597) (lf 135249460641806) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735787) (lf 8707908152260916215888) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 125906229469349) (lf 136349106503696) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559225) (lf 8855392010868080934952) (lf 12953559225) (lf 12953559225)) (node (lf 1117015867454570708) (lf 135249997512726) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 139104664461525))) (node (node (node (lf 1006706695) (lf 139104597278908) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674252) (lf 98967589650476) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443753096) (lf 82472499068936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6778560549) (lf 129754720993336) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3391797) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633258007) (lf 117661971955796) (lf 65424633258007) (lf 65424633258007)) (node (lf 62128917192777) (lf 8781713103371979554824) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052578913616040) (lf 9076897063737167347768) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 47832447049751) (lf 3244397) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 139652339056726) (lf 1564851) (lf 1564851)) (node (lf 65426780905495) (lf 8560226076996030562318) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722695761) (lf 9076897081329353392216) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100617059377319) (lf 9297933711458680799248) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 7822284272944942678060) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321749) (lf 8707836062781040951318) (lf 6510321749) (lf 6510321749)) (lf 69826975260759))) (node (node (node (lf 13355835527) (lf 3195139) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 112161863598126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082885) (lf 7674593206973476683784) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047274535) (lf 127556637229126) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 3473729) (lf 87420906365063) (lf 87420906365063)) (node (lf 135801968418983) (lf 94568603549726) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080978823225868432) (lf 107761535320076) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 68726792233005) (lf 8707836088069808390212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851398) (lf 3449251) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091053) (lf 9150368773764572102686) (lf 16980091053) (lf 16980091053)) (node (lf 122609976533143) (lf 108861583835156) (lf 122609976533143) (lf 122609976533143)) (lf 7986913395)) (node (node (lf 22542605918217) (lf 9298275985030361579536) (lf 22542605918217) (lf 22542605918217)) (node (lf 126457260597382) (lf 9298276001523035996206) (lf 126457260597382) (lf 126457260597382)) (node (lf 6510338079) (lf 7231952429390097743908) (lf 6510338079) (lf 6510338079)) (lf 135805995245751)))) (node (node (node (node (lf 1138821) (lf 66528305946681) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468516) (lf 94568603549726) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333810761) (lf 8855355999663247949896) (lf 57730333810761) (lf 57730333810761)) (node (lf 1585320401323098192) (lf 101166210285606) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110510650499205) (lf 3195157) (lf 110510650499205) (lf 110510650499205)) (node (lf 93091568025198314593337380) (lf 116560447045686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 7305793433487435923464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642313) (lf 130857453863016) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731956873) (lf 3293523) (lf 9731956873) (lf 9731956873)) (node (lf 66524279119913) (lf 117659421818926) (lf 66524279119913) (lf 66524279119913)) (node (lf 102762974726248130400632900) (lf 90169483231246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8855504637150434525356) (lf 8707908146763358076998) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1351717) (lf 92368640737296) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9298275992726942973982) (lf 12819226783) (lf 12819226783)) (node (lf 12691900407449987481672) (lf 9003074038853966594068) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 139104933028083))) (node (node (node (lf 9463472261) (lf 1121531563521933528) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 100066832859176) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 78074452492296) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990891) (lf 8707836071577133973542) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3162407) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 116561655005256) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448785) (lf 8560226073697495678984) (lf 5436448785) (lf 5436448785)) (node (lf 136904835899593) (lf 9076689898154307928120) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (node (lf 1116994424628740264) (lf 136352864600136) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8117540287063797563540) (lf 8781478919489890746382) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203907735727) (lf 8781713142954398154832) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 125906229436549) (lf 94567664025616) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734143692805) (lf 9371909852132142661672) (lf 46734143692805) (lf 46734143692805)) (node (lf 778333) (lf 9002839852772854530070) (lf 778333) (lf 778333)) (lf 9298276040563618513108))) (node (node (node (lf 1543626759) (lf 1720444884563640414) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 112161729380396) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 8707538817509052563464) (lf 13758980235) (lf 13758980235)) (node (lf 15638241445) (lf 1507384) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 3473719) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 139652204838996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 134149546344456) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906726059) (lf 7969885260326791331908) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256777044239291965446) (lf 3457393) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548349) (lf 139654083887216) (lf 1548349) (lf 1548349)) (node (lf 119311441748167) (lf 114358739402766) (lf 119311441748167) (lf 119311441748167)) (node (lf 1657386792527921232) (lf 9076870068527682142312) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 127005875314855) (lf 7822230214356251344912) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026932878649892996) (lf 9150666019036560490540) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8389369933) (lf 6789149506826970382372) (lf 8389369933) (lf 8389369933)) (lf 113039213253971785714155574))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 136351119769646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 101164197019656) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798663) (lf 135253218738246) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 3178821) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968320663) (lf 138549069316126) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 134149814779916) (lf 1728595) (lf 1728595)) (node (lf 132507057873069) (lf 9003056050843736145988) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1288081174635470870) (lf 3375485) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592303) (lf 7896017198347805163550) (lf 4362592303) (lf 4362592303)) (node (lf 9076798002144061571222) (lf 1212436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577880275)) (node (node (lf 57727112241161) (lf 1376296) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 7527136372163099492404) (lf 44535120453701) (lf 44535120453701)) (node (lf 1040479) (lf 101166076067876) (lf 1040479) (lf 1040479)) (lf 135805189939383)))) (node (node (node (node (lf 1204363) (lf 13872496543863466033208) (lf 1204363) (lf 1204363)) (node (lf 1044936279962452104) (lf 105563719991326) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455614661) (lf 9372026969911710318676) (lf 114912455614661) (lf 114912455614661)) (node (lf 15101305041) (lf 118758396592166) (lf 15101305041) (lf 15101305041))) (node (node (lf 900799099506311300) (lf 3277079) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702591025331) (lf 138550679928886) (lf 134702591025331) (lf 134702591025331)) (node (lf 7449747471) (lf 8707745983091911983112) (lf 7449747471) (lf 7449747471)) (node (lf 108807751488355205487820840) (lf 1933420) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14026940557) (lf 3490135) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719541) (lf 117659958689846) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307530389) (lf 107761669537806) (lf 119311307530389) (lf 119311307530389)) (node (lf 1957999) (lf 129755660517446) (lf 1957999) (lf 1957999))) (node (node (lf 10773132750418941878276) (lf 100065222246416) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1581121) (lf 9371720700947792756776) (lf 1581121) (lf 1581121)) (node (lf 123709622509769) (lf 91269531746326) (lf 123709622509769) (lf 123709622509769)) (lf 139104664576181))) (node (node (node (lf 10000375941) (lf 1121531562716496056) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 116559507521576) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 8707502788712033533960) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 129753513033766) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 3309863) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002839869819446395028) (lf 138551887888456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7584096337) (lf 114358336749576) (lf 7584096337) (lf 7584096337)) (node (lf 136905372803241) (lf 114361557975096) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117110136283283) (lf 3539297) (lf 117110136283283) (lf 117110136283283)) (node (lf 499755) (lf 136353133035596) (lf 499755) (lf 499755)) (node (lf 9003002018649834291348) (lf 8560172033800502018062) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1080995317913796782) (lf 134154378182736) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1026919682362613892) (lf 131951059927056) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 11953940561512800755716) (lf 9298275998224501112872) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1558297154291384394) (lf 8560172038198548529174) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 9298262528114529304756))) (node (node (node (lf 4764917767) (lf 140204310388959) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 131952938975276) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551710789) (lf 6789140484234552836104) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547845) (lf 127556503011396) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 3391803) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669491) (lf 139652339056726) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556881) (lf 81373255860236) (lf 123709085556881) (lf 123709085556881)) (node (lf 1071986469458493610) (lf 108864805060676) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985488007) (lf 3228021) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 6641584558137745408030) (lf 4094074925) (lf 4094074925)) (node (lf 122610110881943) (lf 127552879132686) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057856721) (lf 135255500439656) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 127005875298439) (lf 9150404794865009737744) (lf 127005875298439) (lf 127005875298439)) (node (lf 5839069255) (lf 8855337970971087274030) (lf 5839069255) (lf 5839069255)) (node (lf 14832804045) (lf 101166076067876) (lf 14832804045) (lf 14832804045)) (lf 140204444672231))) (node (node (node (lf 40133315338245) (lf 3383707) (lf 40133315338245) (lf 40133315338245)) (node (lf 12282405043) (lf 105565196386356) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 118756383326216) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577798375) (lf 129756331606096) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206245908618) (lf 3293509) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076626847213796245654) (lf 131952670539816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150867) (lf 7969876222341210996748) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091621) (lf 134153572876356) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12819095703) (lf 3473789) (lf 12819095703) (lf 12819095703)) (node (lf 4228309023) (lf 7896026205547059920926) (lf 4228309023) (lf 4228309023)) (node (lf 1777753) (lf 7305793440084505690132) (lf 1777753) (lf 1777753)) (lf 2007157)) (node (node (lf 57728185999369) (lf 1490998) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852103) (lf 8265060178308352278580) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114603743) (lf 8707745998485074772004) (lf 17114603743) (lf 17114603743)) (lf 9150697582724241866934)))) (node (node (node (node (lf 1409359877) (lf 136905775554745) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 117658348077086) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013063) (lf 9372026971011221946454) (lf 119311039013063) (lf 119311039013063)) (node (lf 942181) (lf 1359910) (lf 942181) (lf 942181))) (node (node (lf 900812294115631236) (lf 3473695) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 103916265447589) (lf 116561118134336) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449665551) (lf 7674737322161552801800) (lf 7449665551) (lf 7449665551)) (node (lf 132506789404873) (lf 2015350) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 3277145) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 112163071557696) (lf 136902151184567) (lf 136902151184567)) (node (lf 134705007239381) (lf 127552879132686) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584210991) (lf 8560262142076933308496) (lf 7584210991) (lf 7584210991))) (node (node (lf 99517413531813) (lf 116557896908816) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028284) (lf 8855256902879259574312) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904298930389) (lf 114359276273686) (lf 136904298930389) (lf 136904298930389)) (lf 139104933028021))) (node (node (node (lf 13221666949) (lf 1711436585126035516) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884109) (lf 136350717116456) (lf 130304812884109) (lf 130304812884109)) (node (lf 7969930299079227113608) (lf 81372987424776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693637) (lf 108863999754296) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 3359023) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796967) (lf 131955086458956) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843418185) (lf 8707908112678497615880) (lf 62127843418185) (lf 62127843418185)) (node (lf 9150666052579048063144) (lf 118759604551736) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 116560313360530) (lf 3342691) (lf 116560313360530) (lf 116560313360530)) (node (lf 1414164371881738282) (lf 138552693194836) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 48934106488855) (lf 7969885230639977381902) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974385) (lf 9076843038133824847960) (lf 1974385) (lf 1974385))) (node (node (lf 10846928735012546469894) (lf 6715326490739862650896) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 125907840344261) (lf 7822230229749414133804) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827027) (lf 108861718052886) (lf 1827027) (lf 1827027)) (lf 69827109511271))) (node (node (node (lf 11208302727) (lf 140204243140798) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 98967723868206) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 9002749773083725561864) (lf 59928551661581) (lf 59928551661581)) (node (lf 1892455) (lf 135253084520516) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 3350935) (lf 3154370575) (lf 3154370575)) (node (lf 101717107859607) (lf 139654083887216) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178546321) (lf 90169349013516) (lf 132505178546321) (lf 132505178546321)) (node (lf 68727060930637) (lf 9002947964452679057476) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 819742003734659206) (lf 3252619) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 9150341752166807830558) (lf 12953559213) (lf 12953559213)) (node (lf 135804116164807) (lf 82473304375316) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507124990160) (lf 134156391448686) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1035927981128999046) (lf 8855337954478412857360) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007083520135) (lf 8855446057362144362542) (lf 127007083520135) (lf 127007083520135)) (node (lf 1826911) (lf 129753378816036) (lf 1826911) (lf 1826911)) (lf 136905775440055))) (node (node (node (lf 79791760605864921497911300) (lf 3293449) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308953267) (lf 117659824472116) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 134149546344456) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911047) (lf 1704016) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 3260743) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558581) (lf 100067101294636) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134419) (lf 114358605185036) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091565) (lf 8707800060372300988486) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12953313425) (lf 3383707) (lf 12953313425) (lf 12953313425)) (node (lf 8523341855) (lf 9371765731446508404766) (lf 8523341855) (lf 8523341855)) (node (lf 53332287348809) (lf 8560181044298291658772) (lf 53332287348809) (lf 53332287348809)) (lf 68727597867061)) (node (node (lf 101716168335497) (lf 1736788) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964745) (lf 8855401025763917086774) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114587295) (lf 114360215797796) (lf 17114587295) (lf 17114587295)) (lf 66528440393833))))) (node (node (node (node (node (lf 155655) (lf 66528440164409) (lf 155655) (lf 155655)) (node (lf 128104447385737) (lf 2064508) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 9298276005921082507318) (lf 57730333745221) (lf 57730333745221)) (node (lf 1585320401457348696) (lf 129753378816036) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110510650499207) (lf 3375377) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325255864357) (lf 105565330604086) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 8560117987306438590472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266164902) (lf 135254426697816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023080250851336) (lf 3539279) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 66524279136297) (lf 136350985551916) (lf 66524279136297) (lf 66524279136297)) (node (lf 48933972254741) (lf 135249326424076) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127393965) (lf 8781623065464292442182) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15033680016) (lf 3539327) (lf 15033680016) (lf 15033680016)) (node (lf 12819292335) (lf 9150593953745941037086) (lf 12819292335) (lf 12819292335)) (node (lf 66526426865737) (lf 8707836061681529323540) (lf 66526426865737) (lf 66526426865737)) (lf 112434676557187077582258228))) (node (node (node (lf 2483200005) (lf 136905641238713) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 94569274638376) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 76974940848136) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990885) (lf 108862791794726) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3227941) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 138551351017536) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 9076689871766028861448) (lf 1712209) (lf 1712209)) (node (lf 136905372803301) (lf 7674737348549831868472) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184553) (lf 138551351017536) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510330671253) (lf 1163278) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192090799) (lf 9003056057440805912656) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99517413499013) (lf 138548129792016) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 9150539916047970631720) (lf 106115624304824) (lf 106115624304824)) (node (lf 1117012018962530504) (lf 1228822) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 139104664461493))) (node (node (node (lf 1543577607) (lf 139104060407996) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 100067101294636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 7231799291609604079624) (lf 1663051) (lf 1663051)) (node (lf 15906709733) (lf 130854232637496) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 3424565) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424633159703) (lf 131955623329876) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750363153) (lf 9003074032256896827400) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449976939) (lf 134152767569976) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256777031044682629126) (lf 3285391) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564843) (lf 136354475212896) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215151174) (lf 8707800029585975410702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992464) (lf 134154915053656) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 96218610196615) (lf 8855220860888101011472) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840311429) (lf 8265006130714777223212) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510321741) (lf 118757322850326) (lf 6510321741) (lf 6510321741)) (lf 69826975031351))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 116559910174766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323595) (lf 8560036922513145774088) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986864231) (lf 129755660517446) (lf 7986864231) (lf 7986864231))) (node (node (lf 96216999387271) (lf 3506497) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968418967) (lf 116558836432926) (lf 135801968418967) (lf 135801968418967)) (node (lf 1080987069898653840) (lf 108861046964236) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 110016382146554406048989228) (lf 9002983993249698086980) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1302559) (lf 3506553) (lf 1302559) (lf 1302559)) (node (lf 1135012671898681516) (lf 9371729702649489375262) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 135804116066455) (lf 114359142055956) (lf 135804116066455) (lf 135804116066455)) (lf 16577896691)) (node (node (lf 57727112241189) (lf 9372062961325334003728) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575462789254) (lf 9372062977818008420398) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 778327) (lf 7969822192339821985828) (lf 778327) (lf 778327)) (lf 140204310323415)))) (node (node (node (node (lf 1204357) (lf 66527500640313) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 95668115193886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852041) (lf 8855392028460266979400) (lf 48933703852041) (lf 48933703852041)) (node (lf 15101321433) (lf 107763280150566) (lf 15101321433) (lf 15101321433))) (node (node (lf 110512261111941) (lf 3277077) (lf 110512261111941) (lf 110512261111941)) (node (lf 93091568025198314593337364) (lf 117659958689846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 7674728314962298044424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642281) (lf 135255500439656) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14026940559) (lf 3391829) (lf 14026940559) (lf 14026940559)) (node (lf 66524816023593) (lf 117659824472116) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762974726248130400632852) (lf 90169483231246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368015970476) (lf 9003056051943247773766) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 29140078370853) (lf 94567664025616) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 7379472340983537303592) (lf 17114325167) (lf 17114325167)) (node (lf 123709622509781) (lf 130851816718356) (lf 123709622509781) (lf 123709622509781)) (lf 136905641320661))) (node (node (node (lf 10000343173) (lf 1121531563521933496) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 105564391079976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906181) (lf 7231763262812585050120) (lf 128107668906181) (lf 128107668906181)) (node (lf 133056612319460) (lf 118758396592166) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 909820592747806859) (lf 3211559) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 6936804533563976614036) (lf 117661166649416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 8707800026287440527368) (lf 6510223433) (lf 6510223433)) (node (lf 136904835899561) (lf 108863999754296) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801122323) (lf 3473761) (lf 46732801122323) (lf 46732801122323)) (node (lf 1116998273120780456) (lf 139651399532616) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9003002018649834406036) (lf 101164599672846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773485231) (lf 9003074071839315427408) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 810742502202318980) (lf 105562780467216) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 55531042086981) (lf 8855446054063609479208) (lf 55531042086981) (lf 55531042086981)) (node (lf 761939) (lf 9076626829067826954262) (lf 761939) (lf 761939)) (lf 9298276040563618513076))) (node (node (node (lf 2617368583) (lf 1720444884563509310) (lf 2617368583) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 116559775957036) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128656552321162) (lf 82472499068936) (lf 128656552321162) (lf 128656552321162)) (node (lf 16443613413) (lf 108864805060676) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891648401540) (lf 3178809) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104703966975552176150) (lf 131955757547606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178579145) (lf 135249057988616) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943819) (lf 8560181070686570725444) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488019) (lf 3482023) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 138555109113976) (lf 4362575925) (lf 4362575925)) (node (lf 135804250415315) (lf 8707836058382994440206) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107241) (lf 130857453863016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100617059360903) (lf 9150395787665754980368) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276696404100) (lf 9298239971626505338924) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15101305045) (lf 8560036937906308562980) (lf 15101305045) (lf 15101305045)) (lf 140204444672243))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 107761266884616) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798631) (lf 1622086) (lf 7986798631) (lf 7986798631))) (node (node (lf 6420178585566483398790) (lf 3195205) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010591510958326464662) (lf 94569274638376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167571) (lf 135249326424076) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639757) (lf 9076843027138708570180) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1288081174635470862) (lf 3391869) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362592287) (lf 9150395795362336374814) (lf 4362592287) (lf 4362592287)) (node (lf 9076770979996205891734) (lf 7231952420594004721684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577880243)) (node (node (lf 31338833158153) (lf 1409068) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964805) (lf 7896071253637961613364) (lf 48933166964805) (lf 48933166964805)) (node (lf 778271) (lf 7305793448880598712356) (lf 778271) (lf 778271)) (lf 9372063017957968363734)))) (node (node (node (node (lf 80273610948740) (lf 13872496543862660726840) (lf 80273610948740) (lf 80273610948740)) (node (lf 1400875) (lf 109961766567966) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 9150593984532266614870) (lf 119310502125765) (lf 119310502125765)) (node (lf 15101272273) (lf 127554489745446) (lf 15101272273) (lf 15101272273))) (node (node (lf 7379454313395251101828) (lf 3359007) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 99517816152213) (lf 139650191573046) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449698375) (lf 9002893888271801679880) (lf 7449698375) (lf 7449698375)) (node (lf 108807456308923179341512744) (lf 135255903092846) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026940553) (lf 3539287) (lf 14026940553) (lf 14026940553)) (node (lf 101717107974313) (lf 136351656640566) (lf 101717107974313) (lf 101717107974313)) (node (lf 134704470319301) (lf 108861181181966) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826572574827) (lf 130855172161606) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10773348923201055662084) (lf 105562780467216) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1441187619047702584) (lf 7822230227550390878248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136904298930391) (lf 101165136543766) (lf 136904298930391) (lf 136904298930391)) (lf 134706483601589))) (node (node (node (lf 11074117765) (lf 1121530463204868280) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 117659019165736) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013001) (lf 8781289765007005958152) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 134151559610406) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217674757) (lf 3326247) (lf 42334217674757) (lf 42334217674757)) (node (lf 9002857884217955877012) (lf 139651399532616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223377) (lf 8560262102494514708488) (lf 6510223377) (lf 6510223377)) (node (lf 132506789159081) (lf 8560262128882793775160) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136283269) (lf 3162467) (lf 117110136283269) (lf 117110136283269)) (node (lf 516147) (lf 138552156323916) (lf 516147) (lf 516147)) (node (lf 1761367) (lf 8781532962685419290638) (lf 1761367) (lf 1761367)) (node (lf 1144046262788374702) (lf 135253889826896) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1026919682631049348) (lf 136349106503696) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565910847266820) (lf 9372080988917983051816) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1827037) (lf 107762206408726) (lf 1827037) (lf 1827037)) (lf 9298276040562678857908))) (node (node (node (lf 4765048839) (lf 140204310388927) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 136350985551916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 7969732104954111623176) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547813) (lf 129755526299716) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080514063) (lf 3473723) (lf 2080514063) (lf 2080514063)) (node (lf 105015777091751) (lf 131956428636256) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178579089) (lf 82472767504396) (lf 132505178579089) (lf 132505178579089)) (node (lf 1941613) (lf 7969930296323065118788) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532423) (lf 3277173) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 6715371534432717832222) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415303) (lf 130851414065166) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587536) (lf 130857722298476) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 819750800968704134) (lf 9297978747454954586128) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12027736550504451858438) (lf 9371846805035894243374) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16980353237) (lf 108862657576996) (lf 16980353237) (lf 16980353237)) (lf 140204444672215))) (node (node (node (lf 40134926016521) (lf 3178761) (lf 40134926016521) (lf 40134926016521)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (node (lf 130306960662733) (lf 127552476479496) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638257863) (lf 130855843250256) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206245908614) (lf 3162439) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653869361651826838) (lf 136350717116456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309199059) (lf 107761535320076) (lf 16309199059) (lf 16309199059)) (node (lf 132507057823949) (lf 135253084520516) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14966579351) (lf 3506557) (lf 14966579351) (lf 14966579351)) (node (lf 8523341879) (lf 8855256897381701435422) (lf 8523341879) (lf 8523341879)) (node (lf 53332287348821) (lf 7674728321559367811092) (lf 53332287348821) (lf 53332287348821)) (lf 66528306159669)) (node (node (lf 101716168335525) (lf 1572928) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 9298122882434240004148) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101321375) (lf 107763145932836) (lf 15101321375) (lf 15101321375)) (lf 9372063017957162926262)))) (node (node (node (node (lf 2483101701) (lf 136905775456473) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 131951999451166) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 9372026976508780085344) (lf 128107132035271) (lf 128107132035271)) (node (lf 942183) (lf 8560118003799113007142) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3490079) (lf 1138699) (lf 1138699)) (node (lf 103916265447573) (lf 117660629778496) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920488879407054918) (lf 7969885227341442498568) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 132506789404841) (lf 7305793459875714990136) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5570224147) (lf 3342681) (lf 5570224147) (lf 5570224147)) (node (lf 136901614297257) (lf 116561118134336) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510599237781) (lf 129751902421006) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523735147) (lf 8707836094666878156880) (lf 8523735147) (lf 8523735147))) (node (node (lf 95119098552453) (lf 117657408552976) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028280) (lf 7379562412976084877352) (lf 175926223028280) (lf 175926223028280)) (node (lf 136903762026697) (lf 118757322850326) (lf 136903762026697) (lf 136903762026697)) (lf 136905641205973))) (node (node (node (lf 13221798021) (lf 14020088509751603462204) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 138549740404776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560226109437932765320) (lf 6789068426640514777096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693605) (lf 114361557975096) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3457327) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772698647) (lf 136353133035596) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192781) (lf 9003056017858387312648) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855486620552901755048) (lf 9003056044246666379320) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 954862087049461892) (lf 3178857) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 139652204838996) (lf 1564861) (lf 1564861)) (node (lf 65426915254295) (lf 8560181040999756775438) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946281) (lf 127557845188696) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10847144907794660253702) (lf 9150296708473952649232) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 112713432342661) (lf 7896017206044386557996) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827019) (lf 8560226081394077073430) (lf 1827019) (lf 1827019)) (lf 69827109511255))) (node (node (node (lf 13355786375) (lf 140203706269886) (lf 13355786375) (lf 13355786375)) (node (lf 105015105872015) (lf 100067235512366) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 90169080578056) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944167) (lf 1605700) (lf 7449944167) (lf 7449944167))) (node (node (lf 81604190059559036492267526) (lf 3375425) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669479) (lf 138555109113976) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353681) (lf 91268860657676) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727060930605) (lf 9076734940747651481668) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963857191810515078) (lf 3277175) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980123837) (lf 9371702681051725103134) (lf 16980123837) (lf 16980123837)) (node (lf 118211661586583) (lf 90169885884436) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124957392) (lf 135255903092846) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1035927981531652230) (lf 8855355968876922372112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023044231) (lf 9150593962542034059310) (lf 127008023044231) (lf 127008023044231)) (node (lf 6510338135) (lf 130852890460196) (lf 6510338135) (lf 6510338135)) (lf 136905775308983))) (node (node (node (lf 9740205152082650513412) (lf 3326217) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308920467) (lf 131953475846196) (lf 16308920467) (lf 16308920467)) (node (lf 121509793800333) (lf 1114120) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911015) (lf 127557845188696) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 3391821) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772813353) (lf 105564659515436) (lf 31339772813353) (lf 31339772813353)) (node (lf 16309182611) (lf 8707836057283482812428) (lf 16309182611) (lf 16309182611)) (node (lf 132507057627309) (lf 9002947965552190685254) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 15100797073) (lf 3408255) (lf 15100797073) (lf 15100797073)) (node (lf 12953575607) (lf 9150449838557864919070) (lf 12953575607) (lf 12953575607)) (node (lf 66526963769431) (lf 108861583835156) (lf 66526963769431) (lf 66526963769431)) (lf 66528306044981)) (node (node (lf 128105521160359) (lf 1753174) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 9150593966940080570422) (lf 57729259986953) (lf 57729259986953)) (node (lf 1843297) (lf 8707836070477622345764) (lf 1843297) (lf 1843297)) (lf 66528440393817))))) (node (node (node (node (node (lf 1161938600137375748) (lf 66528306077785) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128105521160329) (lf 2080894) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166948361) (lf 8265060184905422045248) (lf 48933166948361) (lf 48933166948361)) (node (lf 1585320401457348688) (lf 130852890460196) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261111943) (lf 3457297) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325255864341) (lf 109963377180726) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707800064226900869260) (lf 9076626821371245559816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 1769560) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 3244369) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542185) (lf 138550008840236) (lf 35737953542185) (lf 35737953542185)) (node (lf 64327403610133) (lf 81373390077966) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007368016167116) (lf 9076770970644182138950) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 15033958558) (lf 1179664) (lf 15033958558) (lf 15033958558)) (node (lf 12819292319) (lf 9150666011339979096094) (lf 12819292319) (lf 12819292319)) (node (lf 66526963769417) (lf 118757188632596) (lf 66526963769417) (lf 66526963769417)) (lf 112434528969722038816768052))) (node (node (node (lf 4630683653) (lf 136905641107641) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 95668786282536) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 8707493781512778776584) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925351) (lf 8707800042780114944038) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3260709) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 139650862661696) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 108860778528776) (lf 6510223437) (lf 6510223437)) (node (lf 132506789388489) (lf 7969885253729721565240) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161436819) (lf 3375457) (lf 14161436819) (lf 14161436819)) (node (lf 864792845495992488) (lf 123158724870216) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 134704470204565) (lf 7305739393590442262542) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203907735783) (lf 9076843033735778336848) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 125906229502117) (lf 139647641436176) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 9298113868637915480104) (lf 1613893) (lf 1613893)) (node (lf 1117015867454570696) (lf 7305739397988488773654) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104664330421))) (node (node (node (lf 2617319431) (lf 1139544861982818492) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 105564659515436) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 630859) (lf 7674521149379438624776) (lf 630859) (lf 630859)) (node (lf 16443580645) (lf 134152767569976) (lf 16443580645) (lf 16443580645))) (node (node (lf 918813498284261508) (lf 3359031) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93694038668630720082395158) (lf 136353669906516) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192721) (lf 129751499767816) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040960235) (lf 135252279214136) (lf 16040960235) (lf 16040960235))) (node (node (lf 10256777044239291965458) (lf 3375473) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1466539) (lf 136355548954736) (lf 1466539) (lf 1466539)) (node (lf 103366625961301253300994070) (lf 8781587005880947834894) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657386792662171728) (lf 135254426697816) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 127005338443943) (lf 9150368766067990708240) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276964864197) (lf 8265060173910305767468) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8389402717) (lf 135249997512726) (lf 8389402717) (lf 8389402717)) (lf 113039213253971786519461942))) (node (node (node (lf 13355901063) (lf 3293443) (lf 13355901063) (lf 13355901063)) (node (lf 1071952929991475342) (lf 117659421818926) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082829) (lf 8707610875103090622472) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927751) (lf 130855172161606) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938927759) (lf 3522881) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015642742935) (lf 117658348077086) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080987069898621072) (lf 114358605185036) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 139104396091627) (lf 118760409858116) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1288063580368977934) (lf 3187075) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564735) (lf 6715425577628246376478) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571270) (lf 118757188632596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16443662547)) (node (node (lf 31338833174537) (lf 9372080975723843518480) (lf 31338833174537) (lf 31338833174537)) (node (lf 126458200121478) (lf 7527091336166825705524) (lf 126458200121478) (lf 126458200121478)) (node (lf 8523604055) (lf 8560118002699601379364) (lf 8523604055) (lf 8523604055)) (lf 140204310323383)))) (node (node (node (node (lf 1138823) (lf 13872496543863466164312) (lf 1138823) (lf 1138823)) (node (lf 8560118005452542083208) (lf 98966650126366) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 9372026963314640552008) (lf 57729796874249) (lf 57729796874249)) (node (lf 15101321425) (lf 108862791794726) (lf 15101321425) (lf 15101321425))) (node (node (lf 110512261177481) (lf 3162391) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716973740197) (lf 131953610063926) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747527) (lf 7969876220142187741192) (lf 7449747527) (lf 7449747527)) (node (lf 62129453998121) (lf 1900648) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731940489) (lf 3359063) (lf 9731940489) (lf 9731940489)) (node (lf 11511308765289750364200) (lf 105565330604086) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 119311307530437) (lf 91268994875406) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298226494919463764140) (lf 9076843028238220197958) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 24741763391493) (lf 95667175669776) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325151) (lf 7822194198753371848744) (lf 17114325151) (lf 17114325151)) (node (lf 119311441764553) (lf 7305649325995941199894) (lf 119311441764553) (lf 119311441764553)) (lf 136905641320629))) (node (node (node (lf 11074084997) (lf 1121531563521802424) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856010252) (lf 109962437656616) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502109321) (lf 7305550239107557474312) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 8707908129171172032550) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3227943) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 131954818023496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 9002947931467330224136) (lf 7583965257) (lf 7583965257)) (node (lf 128108474212521) (lf 8781587028970692018232) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1243039678052057092) (lf 3490145) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1116998273120764072) (lf 116561923440716) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 9002984002601856041108) (lf 7305793436785970806798) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773452463) (lf 129756331606096) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1026919682631073957) (lf 112159850332176) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 46734412128261) (lf 9150666016837537234984) (lf 46734412128261) (lf 46734412128261)) (node (lf 761931) (lf 7305793441184017317910) (lf 761931) (lf 761931)) (lf 9298276040563618382004))) (node (node (node (lf 4764852231) (lf 1720444884026638398) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567594852390) (lf 117659287601196) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 6125057697579801018376) (lf 1679437) (lf 1679437)) (node (lf 15906676933) (lf 114362363281476) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3211577) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 136353804124246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912724066449) (lf 78074720927756) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040943787) (lf 9002902928456405270596) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532435) (lf 3539313) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 139654620758136) (lf 4362575917) (lf 4362575917)) (node (lf 119311441748119) (lf 8781623034677966864398) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107217) (lf 9076897090125446414440) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 127005875364007) (lf 9297969740255699828752) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964839556) (lf 6715425586424339398702) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15101305037) (lf 8707610890496253411364) (lf 15101305037) (lf 15101305037)) (lf 136905775538391))) (node (node (node (lf 22541129293831) (lf 3482023) (lf 22541129293831) (lf 22541129293831)) (node (lf 1466419) (lf 139649654702126) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 108860778528776) (lf 121510062301381) (lf 121510062301381)) (node (lf 6912794663) (lf 118761215164496) (lf 6912794663) (lf 6912794663))) (node (node (lf 711647915559436422) (lf 3227973) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651925158) (lf 116559507521576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704933395) (lf 1146892) (lf 5704933395) (lf 5704933395)) (node (lf 139104127639725) (lf 127556503011396) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10551960982613777367054) (lf 3416479) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523358271) (lf 9297969747952281223198) (lf 8523358271) (lf 8523358271)) (node (lf 9076798002144061472918) (lf 7674674278363839266836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16309182643)) (node (node (lf 57728185999397) (lf 1425454) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 8265006135112823734324) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523603999) (lf 7969876235535350530084) (lf 8523603999) (lf 8523603999)) (lf 9372063017957968363702)))) (node (node (node (node (lf 1089541) (lf 13872496542763149099064) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 112160789856286) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 9371954913417183887446) (lf 128106595147973) (lf 128106595147973)) (node (lf 1013431976714764496) (lf 129753513033766) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 900812293645844612) (lf 3408159) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322573477) (lf 109964048269376) (lf 134702322573477) (lf 134702322573477)) (node (lf 5033746447) (lf 9076680864566774104072) (lf 5033746447) (lf 5033746447)) (node (lf 108807751456828358694338600) (lf 1949806) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 936828446616682632) (lf 3178841) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 136901614297269) (lf 138550679928886) (lf 136901614297269) (lf 136901614297269)) (node (lf 117112149942421) (lf 114358739402766) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523751535) (lf 134153707094086) (lf 8523751535) (lf 8523751535))) (node (node (lf 10773348927599102173188) (lf 109960827043856) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1441187619047702584) (lf 9150395800859894513704) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136903762043081) (lf 107762206408726) (lf 136903762043081) (lf 136903762043081)) (lf 139104933028069))) (node (node (node (lf 13221601413) (lf 2072701) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 123156577386536) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 9076437670186895654920) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258149) (lf 135251071254566) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3391789) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424645268) (lf 116561923440716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965201) (lf 8707836055084459556872) (lf 7583965201) (lf 7583965201)) (node (lf 136904835670185) (lf 9002983986652628320312) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 98966046916740) (lf 3195235) (lf 98966046916740) (lf 98966046916740)) (node (lf 516139) (lf 131955623329876) (lf 516139) (lf 516139)) (node (lf 48934106587159) (lf 107761669537806) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144046262788341934) (lf 8707908156658962727000) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1368103) (lf 138548129792016) (lf 1368103) (lf 1368103)) (node (lf 11953940565911115702276) (lf 7084360466799689891884) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1810643) (lf 7674737329858134196246) (lf 1810643) (lf 1810643)) (lf 2023543))) (node (node (node (lf 9597689991) (lf 140204243271902) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 138550008840236) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 8560027915313891016712) (lf 44535388872717) (lf 44535388872717)) (node (lf 15369543845) (lf 130855037943876) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154255887) (lf 3506491) (lf 3154255887) (lf 3154255887)) (node (lf 105015777091735) (lf 136355548954736) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353737) (lf 82472767504396) (lf 132506252353737) (lf 132506252353737)) (node (lf 68726792478765) (lf 8560226106682844512324) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118209782210711) (lf 3309941) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 7084306415907579953182) (lf 8389107757) (lf 8389107757)) (node (lf 119311441649815) (lf 134149948997646) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124990184) (lf 134156257230956) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1035927981531660455) (lf 9371765723749927010320) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023060679) (lf 8855392014166615818286) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980353229) (lf 118758262374436) (lf 16980353229) (lf 16980353229)) (lf 140204444672183))) (node (node (node (lf 9740061023700435124228) (lf 3211529) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16308936883) (lf 112162266251316) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301325) (lf 129751499767816) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257831) (lf 134154378182736) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 3211591) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653868811560468630) (lf 138549740404776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916691) (lf 108861046964236) (lf 14295916691) (lf 14295916691)) (node (lf 132507057823917) (lf 7969930297422576746566) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12819095695) (lf 3539325) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 9150404802561591132190) (lf 4228243487) (lf 4228243487)) (node (lf 48934106603593) (lf 8560172037099036901396) (lf 48934106603593) (lf 48934106603593)) (lf 68727329415253)) (node (node (lf 92919941079177) (lf 1638472) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 9150449851752004452406) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114587351) (lf 8560181053094384680996) (lf 17114587351) (lf 17114587351)) (lf 9372058511608756486326)))) (node (node (node (node (lf 4630585349) (lf 136905775456441) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 136350046027806) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 9372063005305799114848) (lf 114912455614601) (lf 114912455614601)) (node (lf 1594336947366314084) (lf 101166210285606) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 1006739467) (lf 3522847) (lf 1006739467) (lf 1006739467)) (node (lf 134702859493557) (lf 123158187999296) (lf 134702859493557) (lf 134702859493557)) (node (lf 12322848423588385046542) (lf 8560181037701221892104) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 136904835915977) (lf 7674728341350577111096) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703145) (lf 117660629778496) (lf 106115288703145) (lf 106115288703145)) (node (lf 134704738771141) (lf 130851414065166) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523735143) (lf 9002983999846767853648) (lf 8523735143) (lf 8523735143))) (node (node (lf 125905692598437) (lf 123154966773776) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223011896) (lf 7896071247040891846696) (lf 175926223011896) (lf 175926223011896)) (node (lf 136904298930377) (lf 129752439291926) (lf 136904298930377) (lf 136904298930377)) (lf 136905641205941))) (node (node (node (lf 7231862348606289805445) (lf 139104597410012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763674276) (lf 139649252048936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262138234951729288) (lf 8707529810309797806088) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564549) (lf 118759604551736) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 3506479) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508519) (lf 138552156323916) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395921) (lf 9076842994153359736840) (lf 53331750395921) (lf 53331750395921)) (node (lf 9150634525732254580904) (lf 9076843020541638803512) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 116560313360516) (lf 3211625) (lf 116560313360516) (lf 116560313360516)) (node (lf 1548467) (lf 136353804124246) (lf 1548467) (lf 1548467)) (node (lf 65426781003847) (lf 9076689875064563744782) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856946257) (lf 129756868477016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10847144912192706764806) (lf 9297870661063897497616) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 125908377215173) (lf 8264952087519248678956) (lf 125908377215173) (lf 125908377215173)) (node (lf 1728715) (lf 8707800033984021921814) (lf 1728715) (lf 1728715)) (lf 69827109511223))) (node (node (node (lf 10134610055) (lf 1148553160883421374) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 91268592222216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986815079) (lf 114362497499206) (lf 7986815079) (lf 7986815079))) (node (node (lf 87420906365067) (lf 3408193) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802102669463) (lf 139654620758136) (lf 135802102669463) (lf 135802102669463)) (node (lf 1080987069898653896) (lf 91268860657676) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722466349) (lf 114362363281476) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870386419851410) (lf 3342711) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 7084333437505344225310) (lf 12685058221) (lf 12685058221)) (node (lf 135804116164759) (lf 8707601874500905631764) (lf 135804116164759) (lf 135804116164759)) (node (lf 132506990739664) (lf 135256305746036) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1384489) (lf 9150539902853831098384) (lf 1384489) (lf 1384489)) (node (lf 126458200129735) (lf 9371954891426951331886) (lf 126458200129735) (lf 126458200129735)) (node (lf 794719) (lf 134151425392676) (lf 794719) (lf 794719)) (lf 140204310421719))) (node (node (node (lf 9740205152083120300038) (lf 3162383) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1089971177462849682) (lf 136351522422836) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 130305886822541) (lf 7231952413996934955016) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781959) (lf 129756868477016) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 3359055) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524279136309) (lf 112161729380396) (lf 66524279136309) (lf 66524279136309)) (node (lf 1089988771796639890) (lf 118756651761676) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104127590605) (lf 9076734941847163109446) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 15101075615) (lf 3441023) (lf 15101075615) (lf 15101075615)) (node (lf 12953575599) (lf 9150539910550412492830) (lf 12953575599) (lf 12953575599)) (node (lf 66526426882121) (lf 8560226080294565445652) (lf 66526426882121) (lf 66526426882121)) (lf 66528305913909)) (node (node (lf 128104447402121) (lf 1835104) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852101) (lf 9371954895824997842998) (lf 48933703852101) (lf 48933703852101)) (node (lf 53332555800657) (lf 118758262374436) (lf 53332555800657) (lf 53332555800657)) (lf 66528440393785))))))
set_option maxRecDepth 524288 in
private def p37985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x278639b8874939f04942a784fe939727844e78779139527863bd877f13c1424e03d88a3914642464b48876927b1cdc49e48f591ea423e4b38874a07f004481f508d8432098a845c42f211300c41e650878c5a1dac2e05085885a1ae2841c6710d7525c67ea819892db0dac1cb486b92da21ac494860492c325c4409886d90da2582840c059012541fe4ce89930286262283ec6710d7141ee31a8401076541e63998219069141de3b385c091570c3c4558967119941d63d38842a0e7047c09c445f888e171422f40cd8bf60e3c42e40c98192002c066505fa0be1812838c5d307721212837c5f70fd2216a836c37701b605b2835c6b1099a1d7a834c3830f9a216a819c36b2065419e3d187910c5941963de884aa0c70d5c371883aa0c3181c82fc39b20bb24bc49888e4a0b70e0c2f9885b0cf20d742e89059908a1b1c09d50578be6414a82ac5cb0db63e12829c38310b941462a4904f92222262826c5d7108904fe38b8f308277210c42287650c9a18b204dc13b001a04fa04cc09b00120262432c03b0791218e003886510c5412e366844ca083019c82050498f9a216c2dd8770a08f181c822c84f20873dcc49350418aca19fc1f34e8d9cfa39044028e8ca037406c71f88031d09406e40688011c91341e1c6885e920719241e3486f8c9607e435e461385b607f40ed452387122162037c06f008a3692037c1010092184c0378e5e8a2b145429185c080df011c02486131c1e184c024804300de3452038c67703b501be02080f9020201bc03880450092010c0b8901b2016070c5178a090bda05a444d886f1206127c2238a3109960612309c101008e341c3098e10a07f004c07746139a0e011c0218d0f01f201040b880ef1fb2004c0ae85630aba17040b880f90c2540f613d8348a077174c24450398f4220c281bc27305dd40d601d813ca0670d441cd5027a03a233a683cd070d06040403780f90086010468b90331c9e409c1f18417082a406c73782db1c7a39c440682eb038620cc51d50338202010c6838d1701f2406c1d381010086341c68b868300de01c4036804104be097481382db05d6070c71e8e79145e40cc81a84210eb940d67378443100a1ac451d50339cea28e41f385630e2e217c51f50279a0e04040218041204d2cce59980b3160940c608f8160a05b0d3c7b44d0781f2010c02090311a0e40b46894d07808640c4341806f00e201041f183e70aca341c69150318d0603e402081711fb20f9c2b1855d0b82184e3098184a05f13cc2e0502d88260f8c1f086210c4e158c2ae902d0b82118c226800b079540b6309846f09c140ae20b8fd0a053193c23d83cea04f03e48058d1692af086411e488b92d2222a434c86912ad409680e893ea047195c01e83caa043249447940ed82e2056c00980eca03f246480ec9691145406e0b880f2a0330bec5145017883a3f4633a83e29a4314145554d078002106c20e8d191a3618d432f8fd1100202cc34b893f10ca228c4768195076a342c28085050a06341c690811f00720aac09e500b82e2402a48dc94512353f6605480ee912b3f6444a50158cf61a0c1325013833a00527ffcfff112940463898268a01f3f7444d500d8ca21c2a805c0ef0026056a7c6cf8d1205402636387309fa3200432f8fd0a00f077433e868110bd401634183e2a0071a040ed50018246056a7ffc97b124d3ff610c82689ff7174c2954ff982fe27a27fbcfdb0c0d3fd634183e69fe71a0c0ee4ff18b9e132c2424fef84321bec1214fed8daa1d1a7f5c4f30a6123fe4bd88fe911b2514446494392b6250a7f4c7650f553f9e2e784849fcb17447f1c36110893f864b488ec9fbf1a0c0ed490f92f6243a7eec86f120522de4b788b69fb73e0c4944fd992f625aa489c9311225244643689109faf0d741d24fd591e624944544fd386b63ea27e8c0010c6a0ecc34b8fcf91da25a449f4fcd8ef60d5441c4fcb8d1a06346ec4fc98d8e1c227e3c9790e8d2316462896312e13f1633c87309f8708641324fc18ce61ae27dfc2190e06067c11f46c38c421fba360c6c10c421b0a7dec6290c561cc27ddc6210c461cc27dcc6790fdd3ede3a4897992f225ec4a34fb58e8e252e437894a9f673dcc4b54fb18bd61c5c4254faf85ee3eb61a3826c9f573e9c1cc4fa98432090a7d3cf65109d3da638b8f6891d722ac4b388ea9f4b112c2e04fa386c61c144234fa1801603ba7cfc05f01dd3e76437888702053e6e4a483969f33066c1af823c918725bc4614f9788ce17027cac28f1ed93e4e1398f6d84320d7c1a449499f06237a439c3570dba1d1c4a3894910e621ac47f896d107616ac7b64f918ca60f327c7c8a10e6f259c45547358e6a189c39b40f581aa3de2079c0f3001e03d249ac98511cf0e5c438c87111cd230643888c090c3218449a861e9f173e2c4274f8d929a26027c5c981117b253445e4f8984a6251c45dc97b11753e1e279852c9f0b1d1c41d89491f0725bc4b64f8180ae03ba7bfc36d073605b47bec8dd1ef725ec44a4f798bda1c5c1bd884f1eef05b47bac983113b24c444e4f7392f625e27b8c33f05dd3dbe4bc898110e621bc4b5890310763db62d784a09ed70d7c11f4f6986de17ac4278f6787363d964bc897b11b93d8e259839f8bbe181a1cec39f06620e727b0c5e306da05aa305c4490905182630585ab0c11) (ReplayFast.packedGroup 6 0x43d41ea51858a56460e2df848491df241c47751818a4e3e428bfc05d07c125be02e896ea2e317ec0bc5167889602b27d7c3851f5d439e00388b29bef3f841d84df188ae0eca6f6cdf11bee10046f6493fa1ce18d4013893f1fc20ed28aec57d155945067bd816aa1cf18d434a50bb8cf60f927b8cf71074941ee22b907aa10b20d43b288329be30fd41f58df0a0fb193c1e550659f7a1fb282dcfbb20f9402e6ec81e91b913ad633e81d892f71a0c1f2496f8cea0f922b7c6790add257633c915c828b014c0a2494187fa25024adc03322e11a5e3318696929b011c8a0422d86ae08b2076c05f01d9251602f900a927701948b3461980a2186249cc393217524c63fd8eb4925f416c82b49258bce419222fc4a708bd248e324908492433fe44fa48e9880a439a44fc8e9113d2226474888891af24c446b48db926224ba43ec8db10f913c649284f0800f24940034887929a221a46ac96f11a9219e4b7886691fb25bc47e45b392f616ca463c97b118d247e4a2895c920f256c483461f9276187a485c9390c3d16ce48f85b291af248c2d948d5924216ca278c90b09e10cee46b833a91a7235419d486791a60cea003c867000d45f63158708a2f719ec1ef517980b244a287fc05521fd42ae31e90aaa0db17b4836486f8cee21ba801c0652005452633f91488c270194309506f871241ba7f9c0691fe53e8e2eb8fa2a2ef11cc1e5514d868e0d1417750d789e6159a123c1fb229909061208341048d433e028911d219e435a8bac0310832025a8b9c05d07c5439e01390e6a2e304dc8b7c013018945b602e916b8cf60f8a88cc64f22313e4e1c28f92a2cf047c8b3516980b607ec84748b591b622d28b3c2eb02c145961688348a2c702448b0c00b01e1457e018842f05e945763b290e90e5a1fda87dc1e921f51a5e0f4880300fe24f434b500385d6400a7d0cfa10121456e34081d6a18719fc861450b8a164566494890d92de2432873c63521cd455e83b91558b82149609284fe8a2f149428b5153849606f289ec827227945461b08348a29f019417590a8a29b0b6c7ef510980c60f9a847c681221121fe847887ea29708d41a44ff580d23fd22adc5610ab5437603390dc8a27144c2e0514980ce15941f250d380a2434a8a3c5d30a59411e2f09046a28b160456351438c7e14243c3514183ce22ae15f88ab00fd259e4b3887ea1a3012408d82c50a86434487f513f805a025a89ec51f0b4943f632490fca27705c40ae51398ed614c289bc10b012543f629090fc91a325ec468833aa21719d488551358c561cca899c02d012524de33a842507c523e63e48937116914ce01680908a5f14bc2db8532910723e44ad888301b944c63118732a25f19cc35d512d8b7e16f42b3512b868e098a894c02b021e0242893c6470d7d44961a08262a24700ac0878092911f259c44746198c32448615e81bea23300dc88c496985be0cb2476c29d05220d222c5c8ed0a0a25a448c858aa23f1b14372511d8236052286ec6750842437288dc17101dd446623f83caa22f11f423585c0a2171924885455b8ab6170288ac7cd0c59444e3b4834885d30b8c1748348a223105c35e493791b6257a479c969126e187a434c86911e5443e33a8417221b192435f4f438f9601e2040c003029101fe3368f42800301fc0008080a217105c35c510985ba076a883c6c70e6544163a686710e65440e3a69008a12308841a447cba12223b23e3c7cb0c3a1f1a880c66d058a06fa87ec03b21f943fe33781be8c2719dc30950fd885a0f3287dc2bd10120a1c45590d6a1f30024329851f079943de00480110a4204e287acfe111ed43ce3f887f30cf2415a878c5bd090543be33c87f721db18ac39c45538aa6153c2e0456f8fde1cb4316456d8ada16ec2b7500580d24012875c4f30ad543a63b286530c59439e28283b491f7194c28f908a828b0f540a2889311f54396335854307a925063308049128201f443dc92510f50bd602c809685e70bcc1a182f4a1c7191c41186bea1c3191c41286bea1bf216c39c48af81ba22bc4ad8882a1bb155c1f250db801a00240ad50d98012057286bc66300a206fa86ac76510361fca869c11b057a06fc868c149219f22c4449c9451125433610390cb886e0262864c06307c50ade0d0813505670adc19f82b2a18f17841bd884d218b3dd40b54fdf80d23f7a861c55507bd430621486490d7142fe2da81638712216a0afc1630022057a85ec7d70a4542ee18387b4835b00d40d650b986da178c82f497385fa0c1c54247b594fe0c3453947af823e04da388c7b50c4a1eba386c7110c461c3245cc4cb0b9e1232116c5cb0166418c371822d12e6253445c46618cc21a5a85bc21704a542d632b81b48a2f145c2e050b38e2e21ce25b8872a163028406242d985b20b4c1a450af870a0bb26a3c4b71a8d42b627e85c09a8f035c38d8d469f173e2c12950ab8042089c0ca47f58d8e1c3a3f8c7f10c521fd2854c68103b9429e1bf8ffca14b17342e783ce91b3261419d88e911b1258e165897f1193258c46450a38f821ef454a50a1847e091c10d80c6a13f0284063509d89ea1dc24a8c96912a1406e05080ee9d1b406c746509b843600527a1c2bf037d3b0e7618809100e3ae2761cec3101a3d0a84cc8a712ab25144aa509784e60d2275ac7ff0ffa3ad284ac67d0c59)) (q (ReplayFast.packedGroup 6 0x3202990c4030802330298fcedf1932103c77752a58d921132700c341067a07149524dcf98b238040f58dcea63b19540da531b871a4c663ea826b8bee216a133c26b068a099a831c5c52506418a98bc1c305e54c56395930ea627070c949d14d04c94986426926125254b6625492d8a5270c2494945498f7a1522988c5f3261f0e3442e530d9eca2132985c5d110894c262e38fcca60f13ec0944f6f8bde0dec06a84b71edd4c161ae8844a60716dc2b5416f8bde0dec3e2816ea60301840ea52ffa29225ec17752fd86f617bc42752fb8d1a3a3a97cc5f720a53dbe38b8f6f2545230632881b084a7094c46084a0a5ef172c41d48d98f7e09c446c884ca5eb07140e6832aa5e71dac27f52f190264984426416f828621447ba816ea023033c80852eba5d6094a977c651035d4bb63eb885aa5d7227445f48c5918a0a2a974c18d04520ce414552e78b86160c30052e5835e19543288846a4b3178492c52e38b061432970cf7325454b7e2e59062a5bb1acc1094461888e11822a4c4ed0af2152296dc79b10854b661b787170bd63f1a96bc1cd215d4b563f087e725a71bdc375862ca543179c95052d186de2132951c5eb25454b3e1aa87811071259646d8964a59b17441b185f30712211442d885d0dde4aa2957c363255d4b1605e92c4a59708641c68268a59317b41bd92a2a58f1c6442752c5816e0052961c19b04114b0613982b0a57f16f424452bd8c9e0f320e4c1c905d90e5e1cb92bb929220ea95cc7171f8d4ade2df848888bb111c22e52b592f21d12164c1b705914ace1b985e902861f040b782cb2563232444c52af8ba24a12956c6530795075e33e81d6a5571cac1c6826500c209a2954c67902754a9e0f18e14a54b039413152a38e2e213a950c7bd10994a7e11e929d8ca206ca3a5c68d0e954a6e36a883aa533066c157529789e615a294ac58325271dfc409529183720b22947c44709414a360308014a5171c647e3528989824152943c8bd11954a1637d8844a50725d446d8600a5031bf406082429f8f3f1c427527fa01e12828d0c6792341234e13881b911a622f4127527d8afa182293dc37b1eee213293cc6790fd949de33f83dea4eb17ac223926ea4e71c844274c198f7e1f1460c52719f063f32937c84f1f1a1282936c2b524d70d1c11f526989e614a2933c345047d49962e48779107144d6879867922692d263718b48a4c73ecc41c526190da25fa92fc37f04d1144628885c0a4bb1f14426525b86ea49663df884ca4af039c13452559f7619c435e49058cee075a460c8c11209244e4898982a4a719fc8b952518caa06ba927c03b20f901f601c807ca49b05043db82f0a497070c131524986320c6c36052478c9606ba922c06707c1490e4c780db1311490601781b092df10944b751118c924442446d20d050a223291fc66f037945463d887ab04e645428e2c061238944ee02f913a80fb048409b4001915221ec000807ca47b0e3c2fd885aa47717cc42d523980c645aa91bc64b0d750ed628483b4a38301848e052358c5244d2919c035036148c63259082a43b195c90e50c18ea24302917c349245b1da413f51d98cae00f48ec522b80ca0b6c0ed52298072195415581b2a44f129c56a5225806e0f22404c80900362502911c657007a0f3a910c0a52095487e367822280df18ac31187b0800301bc000521d807a0f3290dc5510a96170290cc4630b8104c609881969f2f11dc7cb5177882645da90bc2a1026d46062139180a237017c88d44298c9210a48bb5215807646028bbc03722ed446e086911aa3b707e48ed52018c924802909c1092161484615081b2a05701a4815520d850a4832907c0671fa1481633a9204a41319a400c80fb2411483632081969be3190c6f8520b88921b4a813c27305e12236813830e826322340985209849601ec4f081bca40f20a421986c0a40b1074864520388421afa900c417079547fe34181d891eb23d403c51fd821e02628b0d161012547ee08a8098a3f31afc338875a9f9f042c04c469587663f3c34a512180a24482812c6550365198601483ef032e409433051f784e60e1417851f58b6a15aa8f9c62107c547c60178096a3df18840d851ed86be3ea28f5c0c1090d47a602d8096a3cf192c0d851e5805e467a188d0270621478e0ef8098a3c3015c8efc02b012547760178240a3b719dc32591d983b607640d98f930361475e32b81b2a3ab0d1412151d38cae06c249bc05d126d474602e8fd0a39f40740cb51cd80ba109404a51cb805e02428e4c0570125223644688a6891b00c42188094890f121c2dc848ca38f1bf43ac51c584be470e33e81dca383097c75a451d89fa1db409445138a3a144a11ac78b0c59028e11a86cb014546fe1be83a4a37b181446a8928a3771a040ec51b984f642728dbc2210c5946d629e87c8a367149c1e740a38146088a348cfcf0d2146c656b857d1599419633c9064a35f05948d6c5fd030d46ae7dd9082a35319c4322874d0d75469e32286baa34b0e241a451a38bfa06128d0cfbd0fed467e02c8090a33b174441f48e98cf60f9a2c5c58b11d1466e2ba8a34a333173429551978b9e120a8cac133025141ee011907a876b18fc1da5193867a0bda8c8c031231f19241e5518d8ce6207c35f518b814a031a8c4c1ff00b602528c3c2790251402e8058dd2a1eb) (q (ReplayFast.packedGroup 6 0x8fa939c5eb24e5522603a8c7ca90f0db4a045485a00a15b2a41cfdf0ad94936426924d02d552062db85bf091551fe359875691cf0dbc4735011a5fa40449c0547d8b6a4afaa3dc343055951e610e8348a8ef0d7c0d3879f055d50b62f7942c91cf25ac4bb82c18582239a7cecf9d113551d67c1883aa8e709d47b6545b81d6516aa38c4cd238d51be0d2909ea8db0eec24354218dee5082a35c06503b151a61c482730d62515485e87d728a21c8c84a82eea81b174ca0654678772121aa32c6c7047d518e0798d24a00f453c8038061057544c63109130a8c34714803806502f1517e1dd9412a8bb0d1c1a082aea8b703a400a514384ee1dc21dad1430769516615782b128af00e40d8545584ee1e3c824545384ea0052a28c79f1059513e2e983b927ca14a2a26c1b91a1d4bae836837725d54fee3f393faa89707140758266a893504c004803107ce1102a23c265286e09a2a22c4490896088aa21c21f04d9510601b8442a87f46dc1a4543d806a479aa1dc035216150e6030908ea86f01840ed5435865a50ce0cd820ca8631ac43ae542f84ee0d22a16c0d302d9059e0a18166a8570efc3d48658a853189431087f2a84f091415a54258692508e10e862ca843069c120541fa33e0aeaa0ec037079d506e00981609f1f3e3c0cb541988f21392a0bc057057550560dc8e1aa827110c21c805d07cd504602d81d4a81f03f46774f9584320d7c7ca823c849f0ce4127540d8772120aa05c0a70445502606a85ed02d9501e91e938b019950160d28240a8070d7c11f9401851e0d229ffc5fb071e217a9fec72f0c594fee3f0862ca7f3035c2558104a7ef087490553e18b3a4f829fac3691f354fce7bd93f186da05b29f7c4b70e8d4fb6396920a845b0d4496f822d12ee0cdc9f5c87107354fa61c38348a7cf050c2f4816aa7730d7c0cd93b905694f962df8482a5ef1b6c97b53e38346084a9f0c3b90a5d4f7e31687db039e0bba122c34704891f6e3e887db0c594f761af81a72777086411f53a58e4a1ca4316528b86f24a2a690c4071a410e5e1a88396a5c7170c97146618c861982904c04d2411162e202858aa58f0de496353858c824e929b7c67726dd118625384609f1717ac7c5527b8bde49ea94cc35f253137c60108df0a2bb161c8ae484d8bde213292ec37524b94d4e1b093baa59f01749c2523f80aa48fa8c0c65526a544462e492ce9d8719d488843b5804e0ed275bc03b2301200e76187fb1006200475b447b8ca211ea8d9c6532365474e01e91d2a6170d749855191886246424bdc06912f542d601e90b4a7b74b248218f62a7b3171425e8606a573178425992b8a7af408c88c823ca7ab25dc4389032909b0dec42650af838642ba92ec5e724b94f4e3e887db269d058e2f98162a7a3173c2688616858317bc7bd8f7302d60b0442653cf8bc218129e6d3c9279718b413b8f6ca793071c3948fc2a78f1cac0665051a0a205aa9e2c345067a08fa9e1c30107394f0630293bfa0862132925c38524954ef61b7928aa7771e6c42053b9868e0cfc0cd823ea51b099413480a1251949ae1af926b055d4ede1af8323033649ac94c53b586a249929d9c345067a1bf412151718e0a413246ac38d0e56216229fc53f11a944563e9911486770e3c2fd80cd10b61c9c88a42bb871e45c2126c369042e0e5419d82bb049911ee01a823903690cd6234847b0b810b3e3269364859b0b3c19a82cca76305dc1c680f29283007431b8940a70b107c9c251b3807646ca8e8c43123a14ebe339881d0d7d4eb602c90309a3730ac68d81eb1a1d4eae6858d0f03c630aa9d4c5550fe14e9e363867b0e614e961448196a747165c41953a180120f8a9cfd0f907c54e7602f80f6a73700a43218194a733071413153978212406a383c70701861c229cac47f08794e4e12481bca72318d41d9538f882a185a7fbcff710754e3601a938ca28721a48a1538d8ca208e40d8512f903e44ba9c5c6790e654e2601681389e870fa47a141318c820a2409853879f1e06529c2c11100560252849c6430052424c0ca538387d201e29c0c5ef02d94dfe47783b2a6fb018407b537b9efa0e628ffc06923fd4de632286bca6c3193c018842b26c144163639104a6ef19dc43786bb105210ea1d8c7cb07614dd60fc86baa6e71e2c4215371a0ba3d8a9b7c82503fa1aea99ec03926794db63388730a6d718ac387536980761eba000c01900014d9e02483d4a6cb1b1c84a50e5822a024a47ac8f521c94d8e0d2823ca6c311c41e5535f8f32210a9aec6270e1d4d6e1d987cb00f54d662f19326a23b011488e53578cee07629aac36d073141d62ea836120e94d4e15181aea6a307140e383e6a69f1ba437a862ca69b193c3268528872f171c1cb534b838e1a129a4c369058e0e6446488e0a68f1b342e05345826a1e842975343829e055400a5341899a1be42eb84f30b1e0ee499585290c16419a99fc56d0ae213cc2d4533d85564c7299dc21f04d111862e28460a6731bcc373862ca66f1e4c3d2862ca66b178492c90430c093e2e10b80d71f154cce31486210f614cc6221843b0cea0f9a7c5c3790e423e2a92cc37524b14cbe3048103265b2224499532b8d360f5c21c53298b7e16f42b5532782da08be7ff8604845708bc199822aa64b3b5c65583f11df14c8e71c8e3f080e31aa640c3eb0806) (ReplayFast.packedGroup 6 0x17549af4bdf888e12ac2504bdb97b630745ef55ef833a030c12054db86b61df25edd4db0e2e2f6aa54c379295157b61b78309073157ae37c883eabd323747b992a085931efc16455e7a22a577e2eb95deab9f133493dc6b50ebd236610595cf04210b261ba82ff04e217bc426927b11b225fc067821511920b2413155e58eca1fbaaf1c37f2bc30c941d255df8dfe57763cb883ea93f0e24a4f42358bae413442186ed0dfe08d23bec37d06320e923bac7750efa187a60ec71b1839576e19f82f0abb31e6441f55d7801203c2a8cc3872a31439e02a90e7247d575635b8210aba70e140e183192ba622744c1884d25fa1edc3899292aba70c641bd85ef270205ac06781412ba357449254f7186fa1f5c7b855d1868e42ba053c25b014d573e017931cab9b062c854882c92c70dd43e2896324b9572e3b9882cab771944add55c984f20d22ae3c2191f52571611f95c3806a570632581b2ab7f09ecadec78d213956ee01781b2ab73191c29842559ef63dcc92683472021094612a833704a156de3258240a8cf1334a33527386f249caadac3c10cb156ce3ce878d27f956c633b9436ab5f1e7441a53e786d20e62808c37b20214ac61b993e69bd70dd49514c1f807a475a165c1430bd20b2c958816a982f06346f54c15801a00440484bff8f3a18b25fcc243047e00d48124789806a00cc15647858f0a2fe45ff47858f0a307c3e08c168f0b1efc3e28c148c371e2430d8784ab5b0dbc95153fd8e5a4ff2ad5c0b319dd56a638b8e96ab4f002409c55a586c254d442355a3a0e655aaad0c2b100720abaacfc73f1c8956760168208ab3717bc1bd816aab330d843d385d5108d4e061bd9380ab2f0f0c09a8ffaab2b174c24585bf0a61564e0188486ab2355ac01782acab1f16ec0bc54438cf2510c00a558d87ae1102ac5c64b0c8e0acaac4c4911cd9561e1b785eb07323d9492d558586a23da2ac1c713019e099aac0c62b0c4e1fcaabfc58f09e60ee47fd557d82a64b5aabdc64d0e1155e60d582b2aaef1a043f955758f7e035493d5573839a4b5c02f8266aae317dc42f556f9c86374c1138ce0858f4ac41634f77a5fa0dec2f78f76aadb09a41328061203555ae156953d036155a63288708aacf071c13355658e26212aab1c7c510a15586139879f0f1e4f7aaafc37f2a395576279858f2ab7174c1dc8528aab3191435d95578c4e1c22aaac4a50eb1554e0a9814d00295546aa6806504c50b0e1ba85ef109a0b0c0b5554f806600d4159554d84d2098caa5c67d03b5487e1b092daa05f174c81740a7814e487aa72d4e70056003c0624ccfa9ca333c07d80ff19cd55262eb904d0dda4aa2aa3d417012555163b286c30f55550e27d85c0aa830d3c1cd54b1870e52c2a9fd53d24660ab2926c5ef06f63dec7b9924ca5db0e24976553d855a1954158553b82ea455aa9cc06702c154de1bc80d70e4217ac255844704a507261c381c8a7d309cc9f45517842e545aa9ac2af0ca25162a99c20b0426016c0ee4d1da88a0d22685cd1d044e342aa98c5d70df2211aa97c6511f9154b61b7839aaa57017c0ad55298b223e1aa93c0570121549601b90b0aa4717e40bc55218d6220d2a8fc35929fd52be13994aeaa3b0d641d2551b8ba6120aa8cc5f902ae05e2a8bc71b25d5545634087ee98cb1acc3af4c6183de3852615cc2b1a2207b46854c4f98c2313c0f78c64aa271c9c42c54df8ce2537aa88c4ab01ae040aa60c7c1254f13b4828c5e920a13766a73802b298131466288dd9254e31d2628cc5103d607c46e4550f895649d2937c5eb24dd543602b805b04c5542e1a38297047d4aa691e92a9019954261d283810309499e93383a4aa0f31f470d950583c63782a75c35f051e53aa628cc5103ca317aa81c3cf244600dc11e550186fe0e92a65c35f034a532aa7fc383074953f61af87a50e022102a7dc6770d7553e634c8832a9ef13e43e7878f228543161bd85ef218a4bf2a7ac6c728052fe65fe87bd17f153ce1f78c9aa97f0deca5f54f184e60bb2a0bc059282d53be63e80571a4953b60dc8c5ea9d708cc1a45499a93231f2a74c96b1ee64972a73c02b0121333e6158ccf0202345aa72cc2b184a03f463854e38d3a18b2a70d0830d76537e339885ea9bb1de47a254db8e322b52a6cc68100c20762a6bc6bb210619cc42c54d589fe1702a69c5e906f649740a190c4a85b0ddca1654d186f24a8214ac2950691387e70f8c6903da37428b1c05722c5533e13987d705dd533602c8160859b232416654cb805608f2a5fc21904c63f0c0678713297e4e02a64c1d722b62162a63c059233e00340b054c584d2098c33e94c380b6076aa60c00f018d42a6109820b00b642a28e1c05b238550b638c942d297f3dd497e41c982a60722a5ec7d724794fae9f58976a977140c75154b98bce4b1aa5bd0db233d52d61c58f6ca7bb1bdc9ee54b387161caca309446a9631f74a57c15705e152b61a8836f29570e6c46e94a99ee649caa53d15b1fe60754032856ca94b42643c350078bf60e3c80354a3868e0ad2a50c3511071527e3f4885ea93b1edc426549b8df64d4aa4cccef01f63492a4bd1d30565525633c87f6848b0d7c12282aca927066c12054918f3e068c159548f8dfa090219dc0cd0e460ceaa30c38d0e5e099434093fea00f401ca3093fea91b1be4826548b8dfa)))) (q (q (ReplayFast.packedGroup 6 0x10241fe8e4c92b325643e454cf862e533aa34c31728d125060f889408f2f0d8c3cb416786e6059a9f6c22127d94e160129384a6df191c9b7537784fa57f245fc01d1bf5093645f824c91a707f49bb437186e2234a974c35325d13fde2e38ff6a5ff019c97f526186de4982822ca970b022a6a5cfc5e1208a18125cecb9d0af62e7ab82ca332e0716045175701991e100465a51458b0e4512b7fc2af242a0ab2740cd191d02384ab7ec35710712be630289271ee6212c57c56fb8bc2178c5ae56f9867a0bc2473c8e725bd51d61a89474adef003c00480caadeb31c40f18e10ad871924b614b838bc2178c2ee8b82ade7393c63883f11cbd5bc6290951aaddf194c1e743e580ce0f92b76c00f001203126e6cdcd0c0d5bae56f85871569387623f8e1cadd3400c2b356e79ca60fc473156e58f3e5b92a13d42707915b960d38658ad835afc64796c119695b8e63a8c6d07de31bab50d6a10a615b862df85b90a595b7e1b08846adbb59fc4c153bfa77e181ab6dc5e125a15b661a1833d055d5b5e2f0836f20c15b5682e839cada7048409c546f86be08fca378242ada3167422056cf887a0eec31656cd86de411ab65cff304215b260068275026655aa8cac4f723295a3613b968cad8f102476a56c58df65662b61c03707995afeb5f8ee107e23c0ab60c3ef19395afe1fe84091d95375e71f8c7303da375aa96c3512a595af690e8486ad7700dc24456b998e2079c70856b7897e131455456b5a8b218a43d556b38c8e192c15756b18c920f32b57cf7d2a815ab61a78b04ad572a6c2ba8a9cad530dbc9f556a7959215d456856a586fa0dfc7f94b2f8b8a170c5975427807a509a589c7bf1625542e1af950aad470d8499b8846a78317849e054d584ea53529b5c62526d5535613b94d4ad43408c15947898f12032ab4fc0bf00295a76139838905d9465613a9194ad371944920535d8c424d72117c5e3045e05a2b4cc36d07355a5e1a383412b215a561518530ad270a8429856918f520abab47c5c70b8a2cd2b46c79521390aae8e9852b055614a228dc79528b1144628d8510a83b0acc158835f03612cee2e385c3167550061a88b410afa2d32936cef71e360ff465451a586be49b27ffc64f078d3876327941c96e30d0c19e82b496b700b415a4b5796ae2dc45ad830316a92c1e1a78351160d379e19e82ac9b9b3ffc0b54dcb8bc608bc0b54c858b0627ea563cac70afa160c561429b8536500262bc2732349313e5158a3b060628b20f4cc5703d232140f281f1189d07a662b81f303d2313a642cc5303d6372a62bcc57190a07840f68c4e990b38740f18c8498af379c6e681e718ad5a2e517858714755a2632987aaa84f0d7c01b803b284d2b1e5678575158d5a1e1a3834105693856b438e0b1c2a07cc62f5687ad0e31d40f48c6aad0f07ac0f38e40a947192c32390a1048208fc01994a2ad0b17f40c456838c964632b40d453069159fe46d8606acfb25241ce4e8184963a02b3dc6290c421eaab3cca1f0b0628629f5c35127d652827cdd3b506a23e6ab3bcce9044e375ab3ac58314652df63038fff02d92dc6186830116ed2d5e5ab8b7d060a2dc2948c371252130462e385c50b863042b39ca550afa293a993c5e306da4c9a8aed15d159e15ec558567191b61822a0dc9a30606264a4e1c34f06a2270a808c00f28352ffe7b98f7b04320e14808478d8f1a2ffa49ac36f126a4a82aecc5d52bb1597eb2f8178835b474c97781ad090d59be2ea906710850a363b9828c97df06345f7566d86920b44131566b8c8a3f227bfc3511efd355e6a88d2d1016355ab34c319063e09fab33c651036959963508832acc714ec68a5661a16a06d43288482acbf0b941a4549186465242b2ec7431cf5596eb08964ea1f7360c7998e2921f63ca2b28c2df06510b9617296509f43015c7d055d78016575ab2cc00b001203bab2bc64b29ad59562fb885c8f2f1c043cb8840aca717dc98756518246593e3b6827e859709c41b982caac4317ac06b9620849f093c948564d926a4972b25c94912d94a1e943825092c7050c4b1564983d6386ab23c35b26bd051e1ba8146ac8b403c5ef56438bf243aab20c38504a958fe0c68de0ac7b3784928d25125de2102b1dc35d26bd58e61ae8c1cac6f092c70d56358652392ab19c2792c3158c61a68f68ac5f0d4441d562d89f21702b15c7cf09f2159ab14c7cf0fb24b4ab13c7e30ae158964338896aa6f085ca9b4867842e0d4c4335623886a44cab10c72117bd587e1aa883cac3b18843289532ac3718a48765619863a42bab0bc01120350a36095828ca6bf0df49af517186c645c2b03c19d2c0d4dce1b19372ac2b0d8c1a45613824a1702b05c4492715122e2e9848b2c161222adac6530f61538e35494e28f3b1e74ada52a9a5522112916d22d2c23004c00880f0ac1f1f5c42f560d88921702b05c3b909cd4aa637792a8ac13174c2e0846b0a61581e061823cac0b0e0caf056038ede13ec13f560184f60bbaa5fc1c3070a52fa145c271051557fe0e183851f853eae1b78faaabfb13f43b8534984e24d22080cc7d19de040473d55fb8652082a9a4c2fb269157e613e8348abef004c00680c6aac73dec7b9901082970d34af641478bce558a002c14b000a051aafac35525ed57ce121821d0e7157c61c0832b07494d7e18d83a4983b) (q (ReplayFast.packedGroup 6 0x5cf462e87dd03c2387c653806903b5063e40e818f1d0d0ea63338860831f192472e818f15420ea436e86db06222ca435686490c961aac317881f103219cc40e83ff07da38cc30d87dd29864efcad38dd122920174967920522d62ee466d8d0d1b2201447038023057a092c33483b711d6070230dc3ed0c5e25bcba489711e2d0ea659486ad0c921914325881f0ce63bc45d683ed00b6076c78987dd12dd0c46ba28b28831f063c1d483111549063e1d4818f14ae2ca435686490c8a192c40f881d048223c430d93231c7238fc96783ed1c75186e32288190c96207c935818f07522ca4324862f103a1fe4183830117d21f745fa8de11d32397474381ed0a060fb4434857b18fa186c45348f19cba3a1c1ff8e7a90d300a40cc461b923625542c4861b0a6a25bc78b418f8c962edc6f08b2915421ab432486450c961aac317881f103220743fc818f1cfe39547218ba907da078463b8e651c2e2e444b7418f831e063436f8227178223c44348e5d07fe3a1a434ce7710d2393a5e0d32303da31b463d8869876e21a430d48f197860edc5e088f11d06255430d4bc39c72338c0f08111005646247064bc187da0edc47889550c3639a49678cea977f017480b4bb99bea38242818dfe976f192440c881d1d0e3a642818e5c87532ca455083110c921914352864b0d56207c40c881d26a657643cb95df107e17445db8bb9177e2f041d483071bc50ea65f983a90dbe39525e0c5811d0d2efe5dd8bf10dbe3a4a5ddc307182d2ee65dc8c0d17752ee65df8bc7177216041838eba977f0ea45e083072e762efa5e0c3a90976137c74f4bb797d62edc5e18bc5178216041d48ee51d420a146f74beb963a2fbc36f8beb180e063426184df1bf52fbe5f783a917d6301c0c685811bf92fbe7718df30b022fba6f1c18d1bd2378c2818de4981b0c1c7254b298d5627da56ac36f0bce4c34a964aa18d4a1aac557881d1032207c355864b0d4a19243568c0d1dce52ec5508b29159a15ec562809915aa04547ab4b298aee2b32550c6a50d5a0c445948a390fba2a841808a8ea9773b0451c4ec59e1245247ef8dc5057a38b2606c6ad0d4a0eac1f68a390d4a0c445948aa106022a3c40c881f0d56192cba387dd04e60abcba18e6c96535d1440c881f0c92207435586a51d762ca460694bb1d895d1640f86ab0c922074ba24b29903a1924ba39345103e1aac35286ad1d763a8c59483ed080e3ab4644974b80ba025aba3c6a514fa1aac3529747155d5b762f096dd25a15d1e35283111542207440f86ab0c925d1c18397459d7619ccba28ea2ae9319243258dff1bea5ccc203896f18b95d1e35686a514715d161f68407191245cc7565743867a0cfc8a4897b05d95cfe71283ed1c450c4640c864506225cfaba0c5e30c0e410c426573fae622812188c3110d4a2802760cec119315cf6b9e8c5d03c23222b9ece1f193225ec1f68ca6a8130deca0457398b7e16e429457358be24a5a7abc5cd0a5238162dd86169817302c4ed84b913b9302e26284bf1815376e1ac96d907492ea60f68dda86230c4435686490c8a192c355881f1c0a3d5c5d48cc7013204540878486ab4f00a40f095a71c6a22a42819703a0420eda7abc81d103e381440c862f0d56192c32286490d5a0c447ab83aaab4f06640f082851c694efeb998e2503c23ab2933c5e1277d3d5e36e8f571742499c5248a510af616045279735149949a62e98528a4cf134cb9b4f578dba113c04c8b8f1eae263436e8075193231746448ccb12e300a4281828512e13d5e36e8a489d8337d40f68ea29c0b1914325881f1c0a1b7436d8b8f149538ce6fd8edf1e6638cc014850312e325c41db49d98986131c4ec4e339bf63ccc1428eb29c0b19147494bad9d8238140f08e32975338140f68ec097231f747ef43ab903a3a1a188c3930d5a192432286a50c96207c40c881d0ff25ce418883ab17212e8e00895a6972328e47ab86dd14490eaeb9f973709a62e340bf83ab14712e361ad94fe875728244c580f5147d0c4640e8819103e1aac32586a50c8a192435697392e7e18bc3fc83ab062227fcb8187f907263d5c36e89ff171a2e3e1ad9266971b2e345c7857b0ba649a45c84ba181820902188c44f1dce3d14ba08ee70f023aec6ff839300520c440cb43ab903a206440f86ab0c961a9432286490d5a5ce4b9f83930c5e1fe45d08bad17523b9cba18ba3075637fc7a28ebb0f025cf2ba1cba1175a2ea4773844f0a025d066ff8f451d7600a49068fd59faa0eda5d4c5810af62e8cb9a8ba8ae7f28e451886db07261fe47abcf571d823814778828500525cf6188920cae7716047735099a132186ab9cc6ad10321914b988a3cae6f173c8788616ae6b174c93457339bf20fb46fa573186ba21027c3c5cd0b1a3e1ab97c5e106a20dbc3038927125224cc7b98f8310e24b4441c83990f6e1dcc17c88308fff0d449e793c1125224cc7c1887129421ffc1cc572d92c25282b95c3510dba4aecaa057298f365b7ab93c7472e4b252c49657238df25762b90c3092da9579eaec923d0dda579ab8fc35d29195c761c68858ae3706346fd571987265a12b8bc67507bd5c56304905d2bd95c4e93990430c115c46376920aadab5b5493e570f8dfe1e8c423570d86f64a82b85c0db24fd5c262ee857d0c095c1e2ca8184adcf0de49e055fdadce) (ReplayFast.packedGroup 6 0xfdc769513786b65812890c18912df0d644b750998bbe181283dc36f073140ae2df951a9fab14241db4ec580565102742ce850a86367271ac1151cdd1f2e2078635003e0ecc3e58e348d2341ec200869085ab0b548b24ec18d8e1b2c1344ea18c42189c3854e8381f601da71ac04301fe103c03d48f5808a23d2719d5fd2dc5387e1ab86dd0b8e20ea704c52b255a14b2703ce7103de38f26f9c5f309cd37be2e88b289bd31f642b34de587ae159a6f1c41922fd375e18b90389ba3163c9114107820e539a6c8c67d0e711a5e1bc85c727810a1e1438a78892b12542d9405380a643d202ac0550d2d343601c9210981f1c6c3908c0e99b71d4c35e46e58d8a1cf4372461f8ec60b1430f88b5038131ee02e91f0982f2acc55486e3149130362e3972e980f1a043f64bf5821a25125f9c11f267a20c42ab953897e340fc89d4bef95622fa65438303152d2f560338557082a0f825e9cbd50e2e2f4a5e0c55724892efe02b9136977319e439c4bb7a43a132c9114bad88aa18ec9bf84c896530d744214aa18402026204ac05b005e07dc04a49718ca63e1a4b7c3212a01255625e86db1fed2546338867d0419246e2e991830a6123ae9e7905d27cd1ffe1b785c70ffd233e38c9046919b1354453c6fd0eb5223e06d9516911b0d5c36e8ff68f07178c2e38b7c8ccf1b0459486730d7918661b085d125b5123618193e688df0e0c42d4199804a19040cc43ab80b244fa040c61b103e206440e87f907d212340ef86b308de02041d58619040a07fc7148e231c6a38b46e8863f0a065cfc014920d12de229c4548535123640842c483b70bfa113c08a84e88c33207423786190c3b25545db8ca68c330fa423783ab103a39745dc8561a00a31a21d5c46f1cba207423783e9075645245e043ab903a123474384070ac20eac1028c7c8ac31fe440e88190c361234237881f01023a1c1f684071e2e3ccc5df8cca87571fe440e861b091a11bc74383ed03be140c1d589711b760c3e142830e87571fe440e861b091a3a1c281840703be0eac142830f1b490eae1f4867322e63172040c1df07d212945d683ab040a07fc4b791490a6a158474383ff1de637d43338db5119a0af4028888f010222322b0ce2307fe38b2237c48d103a11bc2b0861d0c3238b230ec61d07e61e0c5e381ff1c491e0e8e8840d205631a230ece290c3307fc8158bc68ac311bc73d881d1d0e20742378561178e0fcc4754561903a206423788cf0f060fa48a48be9091a077c30d818f0ce61fe430c8dff243a408c280830f050e15846c34619903a206423788cf0f060fa48a48be9091a077c30d818f0ce61fe430c840d1bf648748118501061e0a1c2b08d828c33474440e881908de233c3c183e922922fa424681df0c36063c33987f918ba48748118501061e0a1c620856187be1f3c2b08aa10c590c3e15e830f119a187439b8618919f3d14799840d23a2332a3c1c61b103a11bc1f4914917d20af424681df031e1fe414286410f060f34280830f0c3b233c46689510e6e18725f4cdc11b8a10348e88c4c9543112428b4783802e2232237c3e9154211bc55083e90ce64e82237cbc3031e206433983cd079611bc23185170f052f0e2b09276954310a4677848d103a2a8470d8bc3091a08145f480211bc12fa61f48bc30062123440c861b03be2fa474c87f9111a0af46d28beb80b243925f4c48d040a37825e1cc7d103a2fa2550c1ff17d5123640e848d178600c400483e915422fae63e8be99cda0fec7434bc7978e2fa478483f71e412fa61fd840d1e012f1e65c8cb307e6329a5e2ce1f03ce078462e43ab87563c0476983ff1e112f0e24683e9103a00245508bc19d0e39b41f68e5c954319cc1f1448d903a12345508c7d1cba2ee62038e86976f3b4c2038f08975b2eb464c8cb907fe32ca5d6cbad081a101c76f4bad9dce100c7904aa1903a3a1c1f4881d091a2a8463e840d031e0f341e585d31cf6118c7368b918ab649da550ce8707f631f24aac95519720fc4773495587da0fec64c448d903a12344aa83ab07d247ea1d5c3ab1dce0fac79043ab87a20fcc1d54971ae6637fa4aace6d0ce60fa48b9448d87d21234ba58e6c91e3112424448eba3a239b2246c81d1d0e0fa41f98e7b031e0f2c03686730d7a1d4426a848d29de126c74b4783aa520f7a30dc81f1c950eae76f83ed1e01063e1d58b290c92191430d818f1de20fb4789418f8c360eac0c78b2915421924325862f103e20643fc97331cba0fb40148ead1e2e48343c1850311521b6cb8146679d463bcc6fa8db51c460af4142830e8c3b1e1c30e91208c3719cc18886ab22e50c46324881d06223b9c40e83111972207440f86ab16520c4475d818f0d5a192c40c801f07e21fe46ff8f45111a0ae47624311831e2ca455086ad0c92191432586ab0c5e207c40c87f90622186c3338ccb18ba32243c1c0290a060a1484c920c8ccf206440f862f0d56192c32486ad15422ca40c786450622326430dc3fb080e37d47798ea30ff200741428197111a228445382b90e6e25543c1861d1da645247ef8e23224236d2188c311198e101c77843118ff20c441fd84071d463b4c7798df5229200746da888d05720af47ef8e2286231b7436d8c5d19963264281939b00523f520c7cb290d5a192432586ab103e19cc40e8311031e3b046eb840707da))) (q (ReplayFast.packedGroup 6 0x160c86b5825894a045ac11c5f10b1a185ac10c5c70c09607e1258e10b03b1784427581b904248f2af6c4d10ebd35a621d8207087135766ae8cd3044e35a27d3c36f1f4e57b2c0cc5590b4d605e2f1835712a9348e1ab86dd09863fda687cd0f1a460b14684416f8e42036c0b758158e2658dac09c7390eb5604628791169bbf213c39f86069ba733ac1138dde99b3337461281e319b1362e6e98c6b03c6382a6afcd711b160a146af580fa4e63d944b6580d85f60e72c05c165030550c626b9430b01317342cd8616b00f132c30b580589ae185a95fc5d127a2134437c92bea28323742d59140b00717cc98a5801867a0bb2bffc6e72ffe21742da85bd108a0d0436957ff867a0d1442285b90da5148e9fd8522affb1f94be957fb89524a3abfcc6752211276e25684b313b55fde0e19036afeb02cc5845227896612d44d04abb8bfa12cc9138abaafe709a49b28262afe312cc7fb57ef9fbe5e1abf6d1fb19155fae31697b50ce210e2bf4d45b04d15f9e0078009018d53062bc94c0a6f74dec0b552d784e64b5abf2c1f72985359e1e9857f1e0d128e2f284b107a6128a6adcd671ab614ec6b1571184425c42bf1c6e310d55f863e9872f2e395f7e8198f7d20d94cb69968104afbb416442d57db8bba435abecc4fb029e15aa95dc7e50fbe18b28acd4cd001a4202435c35125760e6a301c5e10b8621ac888450d8aea13b430191590a190ec610c83b0afaf08647fe83b184c63ea41d8823cafab17cc23753698a5a4da429457d38bee215abe8c36110855f3e7bd906caf9b17cc2e8885b20b22172b85d70b20d95f2e30982470871504616d9410a70f00740f18047270e06fa11bc233046e0d22be4c6730eda18b2be3c5f30e695f1642185b5222a216abe1d12f103e50a29adc01f0806011c9ad53df8c4e0c5c13986290c424f7abe0d1d32d36121abdfd1d32b295ef61b193730f2e2114bddc6ef0c59416633c9058af731f5c0b157b780c60f82bdac6c70cf618b2741c04300323a0abd9c59f0d6220aabd8c72726715a661a89698a1af170c3024cdb8d661d7215fcebb1e8e0afc71646958be2435a32ec64519b5116e31a865d0e7a116c34a57af8fe6315c3f657ad806e38741e78653108d5eae36480a508995a0e1019682a8f70d64a3d520187c6189c22648f5803e0fc447a4f05a02e00249004d3b9a76353c2488f049a77123c2498d3aaf53148481a57738b8e1784bb952138066484abd3c031079146ee8dd82f103a9439601690e4af4b19dc0ff94c290cf219c46f57a383f647a2607c67d04be1ce25e9cc0f17a5044608891deaf43044c064579f80622faabcec02d21010e7e25a839eaf3713cc2c68528ad3f131c8305013848608fc0509012aae30e0cab8485390a61fb28ebc34706820ab28cdc03d23a647b48eb43118d8219cc18886bc9bdb37b46fd50d981725a7a67cca2d14760c245144a379466466c51b4a9fad562a7a1d8c65126c901ee00f83b100f533ce00690d888b35e6c22c8cf908aa33ca22cc45908b63b52bcdcf1d19fa115c7714f75a4e63dd48365715869a5c52930c30d0739243e3de9260892b179c27685c30c02249c7b9890f109612542a2579991ba4d52bcbc4b50c115d661b785e10b8e5d62bcac4c70c115e4e073838b1ff9495e1c59256a5c34b8449357918be6215a348c6350d215e3e1c4885c9e971a347a54d1f8e36347abc6c5fb20a55dbe1be976eaf1717849635789815e4cba467c379119d3f5e1c18fd6ac6f3494b1b8e96af0f0dfc7e1578589b650c2a20c5e128815e0e8219258aedf0c4c8134e438ef25bf25d4ce43175231da96ec32525b9402e0f981ef18b93186805976f03c23182bc0c6b110655dfe1ae95e0a5073f342be9282aefb0e0c42c577b844e39cabbccf012eef3cc424d8d4aaeeb0de439080d724dd5dce435883aaee30fd42078c8aadeb5bd46fd576f9c160794720576d81ce5462bb5ce711c9e0fbc72f453f8a7e12728dfc359237d5da62f0884aaecf0dd48235765831a3362bb1c36d2a815d86b34954caebf500c1d25727ae4e1822baec37b173d4c86990931e9f3b3e740b6575b81ce0622bacc35120bd4efe1ac93beaeaf0a0c6ff575589ca3c82229c45323795d4e1b98c0b82864a9a4eccc0b097a2762ba8c3fd19195d3e40e923cae670e34b99505da0ba0e62ba6c4a70c0d5d2e1c79318ae930d6419094feae8f249c7bd92b0a4e349c449455db87120c6c3eb95db26bd547e189951ea8f751ec1d2574586c61bec420528586c64a12ba1c687102d5afe04796beae7f085c975c0db25d55cf62ea973b8df64c127d9cfb325f95cce3958268ae5f1bec9dd570392924d52af4c36f2bd146fe18991beadc706c415955a786b2569ab5fc4db087959c62eb921eabfb1e6c1b082b0abd30d34af495ecab4f09cc18982b0aa5b09cc189837d05d9546e2539062aa2f1ac43af54f386de4f02a77c929299f3e0c88854bb8712533aa20c4bf0c0d4efe19083a4a087410c30053b58ba24e6e2f98616a6ff17c42b353239f664ed2742ce851cc14c362f885689bab39946ea822719c942361bf908ca5b717442f88616a59f59c44ba52ad903e48f2935d6bf07f610442038ecca42317dc2e051fb87da0fe464851f18bae210a8e8c405193d37362f183731b99460e20494f2a2cb0fac653513f8806) (q (ReplayFast.packedGroup 6 0x609ac8ac36b20c1644e0328160b2234e94134590f894e1c84b66590d89661c5cb66590b896622323c1c3770966036c3c1582191ba249c4b583993042202cc145909a5be3f6cba648d186da5abc83642c386f63dec7b982c311a1376e3cd8ddaa4b70d4492d8f650919641eab188dcb20b0c7caaf590386a241528c2c5d321b20f0c8c258f78cfe63dac80d2bb31b563fe1b19171078e3ffc3298840b1fb194c1e3566f86ba59bac7dc6a70ebd63e62ea9067107d63de1f3904100c60aeac7ac82d0d4a613431658f38f1a20b435295bf0c595ec690f935306c21e6c2db85b50de61b9cbe2911506861dc4bd88856a13b427437986e731e31f643e7862cb1df087caa958ed8626557ac75cea1220d63a627c9142b1cf1c8cbff58d9a7fe13cc2fd82bb31b215aac72c7fd1071638e2fc934302f159f636e967cb1c3236cbcb58df839618b2c6ec7272ff9636e2fb84f3071e4d0c9ff81792c8663662b8858f2471546e2ef951aa95f0e3c3f494aeac97592c96f58d7a47a15642b28f0881bf038c06f8014b05f171cc178fccaf2b236cbca584f8baa613ac6ac5fb2fb9634e4138842b1a300c495e58cf80624202c66d2fd09264e02867c2c5219d61be224862ca9bf537c35c504f8a8a1c4c3db9790913f17c4c3745e98bd2227a2a3d04f0a8d632e3ad878b2749632601b8f90b18f14f4426524f87be0f84310800907951e662e686170b761e64aec8f57249e14b2c62c67f219147ce1e483c7001247cac61c03100ba024ac60c38d2f9962fe2e88616b0c3618430b58bd84e652c2c5dc3031f3562e63b9883b0daa513ac5bc60b0c59601e1a89354922b173cc03489f8286151c48a889f256162d63e0837302864142c59c5f9252d62c61ac909696c3035c06a8b60a70f0b149c358af84620a6ac56c6770c5962aea2d8178a58325d446d9872a46709cc96082b5062a48cac1ac219067e09e411f8fa9006a00524d7c83b0b9626ba49cc93919f15dd62ca98348b5f626c2d79774b15308649d2947f17f1629e10c92ab2e6623549cb87d30f9a4b4c12155e186b65782989c38526256296376862cb1471ac4266844292f31d244bc92fcb1430c0c17f8a72b13f1744413882110860cf491d589d94fe0bec55148098c662022ab2c4711ffd4c5e1be90af262e070c1a387b72aca0992931c36f06a21ffc2e38399100a202c93196dab1370de425a98998e42411ac4bc6fd1fa551062e29440b12b0d3cb6b58938df61d6ac48d68310b55f761c1835d0bae5f72c47cc7d03ce386ac46d85b05e9369e29e85391b4d622e10f80acb1130c0454b4fad86863eb26efc8e511b623747b9836f0bc2171c6ef983aa94b0e347e152b581ce099a6d6c4a92b5a1c5c95a4da99b4e36b429c8da885130a24a5251b58ec61ff48da54a5a94a065a364c64d0d9218b2c43c237036144060289100a227444c4215885807a6172c41c7212e7d620628395af804a56ba717c5f107cd373e6e798811c5e078c65d588183e20794633587f86c21ec2c3ecf1103ca38927c2c6dd1f094c8646d8f629f0b12cc2e38f84a63f4c7c9908f29081232ca5e2cbc51b1561ee37185cb10d561e66148227198d61de2f8859527a160162e69804b0eb1dec9f558738b8e0e7a7bfc5ed01aa3dfac38c4c71119315e1af8c56b0df13cc2c6856ab0db474c01c852eadd33f7cb7448478bae211ac35c1d722b6215ac34c75d0d8e1d7ac1ac5f1306958ce07580e9002a554cb1951ef8d660b9e108802f04150b8617382e10691076600a821f213647bc0ec4df187d637c2c33c67d04be441ac32c6571a19254e4a18952ab5f046c09850c18ce2430213dc7d104f60bc284ec5d50f32576437986e7108620ac19f8699213a18b2825c18f2b5d029605284672095618e4178081106961862fa8182b0bf191c322883eb00b1664c02585d85464092c2dc00d00120582b3ec3572cfa20ea8a0c36d2a824504b95585984825f5e60f84869c0f381c6fd55c9870a086413181cd06c65f5cae492c4afaf0d8c1c28219207a5f5ac2bc38d10b56156184905caef70e141a3827b2fe5339ebbd8ce6b0931c14c248fa2901307cc4045561862e5582a60c37329813f560138fd4a3f70fec8fd46e58c621b928c1c4012305608e2e69822acd71d34b355853805a467a34ac58d0d295f662fc97d8af370d6ca80570f8b9a5e6a434c5d72e1d190e321886883330a240cc57ab88da5eaa9fbc6f127ed614620f916c853b0a7404d53cda7ba4f32126c8e5049959b61c2966ca8871a04a2148d38c96234aab0c3852ac1509e7ff9426a6930d349a4561d8c8a5872954c36325513dc618d8f709a0f17dc68397112575612e2fb984ab09f0d741c197dcb09b09ec3b857ddafba414ac25d2bb10b561269148240b08f171c51e531987064c6282ed05d0c095f3ebe78926a91f0304a475815b02a411ac22c38d0691610e084823c92c709c44b158418bbe4182b97c3632e5d4a2e2f0928aad3f0d34b4f583f854a0ca2c1ec38505ed60ee2e3886ab07315d46e55303a606185a156c2b5104e0ab2bfbc3152fed60de2f993d0b06b185c26e8182b0670bec9fac35127ea20e2b96c5c90ef215e4b9658318b8e5c0e1a883092e063f32c17cfdb2e1160b636a962eb0571714ba658298b8e5282a60c1432981560e9c0958325f957ae2eb95eab04f) (ReplayFast.packedGroup 6 0x2a4c54a8603151567c65328a5b14de180c5364a7594ea2ad45598603155567be5148a33147e28f4b828602b3db31f472e8d211ad567ae532858114c1306e1bf835b214e423460d8fbd1f76424484a4c1b86fe0864aa690a70022306acf4c4e7332565662fe84b532b12766a86912889d317f427489d91cf5679e12186510479679681e999cac07580c1a459e389f2580ca12564594d229bc506964514c56786c78964f28f14a461809290ac3f0d5459248c5918a587acefc411080a3232ceec0f51425674606d8b7c919f12f446757cfaf9e3d8a5afc0d501ae2d7aafec79b33a257f2cedc43900621102cecc5f72629476e10c835f23da08fca3787572fce06948ed59d78dfa4fdc3ab86990c5967563ae875b0d324b4a342c3d70d09674e15899d1ab4241ca9f2c5b727c950ae0d386a72855673e01590a0a0730c8c81c59cd8cfe19cc2205427878e194ca1359cb8f5265f2ce4c4f30ace019c87559c78d321d62ce2c3d71bd12dee1b7836916f5670e33a856ca517131c94559c1a66a2c5ab51c5d72d4566fe3bc93eab37b4ff468359bb8b862c72cdcc0c332f166de2c8964332ff16443ec997eb2e30d8c2db84f9108665c442259b58c961ae2cd9c6290c421f643d9882ab36339ec69280ff18f966be3018b4e939b00d484f49cb93962732cd6c6fb2bb1616606195ef30b1277e794873d1e5d27364e689deb2f365e405d801493bb12cc25389dc848b4b4c31681a7048966ae220843b0c920f3acd3d38b220e66a2cc3c1ed2125611610c9844a837506c4ca50798fbe41e413f9479257541e631086250c4609fc83c4b7d8bc62df286fd9a7330e437acd4c21d0485669e314862b21bd2dfe2c18a6482b30564c4e8a8496db2db45bf59a5a71621720acd89d334905460ac815100296696548830914e129e63bd877914f1302626384bf1811668e1c786eb0dee612a160c36f124e0b0449959a185f62642c5ec317317947d6253899893c716dc8fa49cd93c61e044e6599b8e262e7ac50d99b13356276c50989cb33f09cc17b599d8e061bc43165979b2f20052904ccff1aa238b465c8dff1e82078c904599b8b06268acccd5c1183e10faa07d40f1cf5665e3cd8fa2b32b426c11e532da65a1822cc9c4b51cf566462c18be0b31f0a6c11e5751886a109c01f56b78bfa1384b5b8e7aa64b4c948c197511d916636219820cb3171a7c355862cb1570e2cc55598989f215aacb1c5df32c5409660f90250a51661e13f9478b30b48042e0598388ca333acc0d34727ed65fe279878d31e265f61e09268b2f705540b8934332f3426c8b359778ae215ac2cb9975a00a48e47e1597389f21dc2cb8c7010f6165be56f8583159565b613c9614b2c730445708ac115062b2c25f9962b2d716bc535596986a25b5acb3d89b14c565968888a6c97c716bc5f14bd18b5e2f425ecc5af17b1658ea778606b2c3075c8ad957096db1e043bc8b6cb2bf426c1a4595d8bfa651acadc31f2a1165662728e7ab2af5eac2e0595585aa40f49d28264a45f0e8418f922eb2a74454393977cb2a34e943ad594fb0be1d7ac1ec1cf30793e7606a8f9cb29b132c1dc8599087529ee567830914f5591606a85ed28121c5cb2258a98246098abffc3630df65d143cb878b3151577639597ff262a16d446a87d30f9a1b6499c95dca3b7476c133571d8f2e44529e4cfa32e5e19541b186f91f5200d410c97e907164094b0a93c90ed24e949fb862c8db34454b8e422b869a2c320c8c6d9032208aaca5c797019a48f4ca4c7cd27f914963b58524af771c04bdd5947958e168c7434c1b9f7a09fa5fdcc1b18322feaabbd04b22290ba6174876d2aed618e36f8746859b0b344bf517d8c4a45f2333c82f30c6199c41a5945afce406aca1c4d128f965064498004800f001c4855271a4e20e7ac9fc5c70c0e3f6c96f4b13967e2c4c5a1593d912a41b2c9dc68d0616205ac9cc3bd007d07a604c81e8b26f1acc41659358b9258bac99c5eb1f5564c60cd8f6aa2df45bc0ae483d8ebe1b549e9883cb25f0d6c37e979b04320ccc3ad875f047e1ca4101864b0d7d64b6b769122abc30c643be833f215d54861ad979b0432429cbc381fd0cee0b54a1b50558b3e54827c4c5c90f02587a199c96f06fe0d6c37e8219312e5784ae2875e86631b6c26090550e8e0ccc1988f88b257135ca8b57e987161bf41af821927ba47b4a1780c32fd14ee61af93b9033604d485059298b9e132c2cf939ab24f081c04c5925887219fca0959238c2a32e2c90c6151dcd628e1dc859d3145647e2ce944ea8cf1bf4a334ac38b022b0ac8ec27928b55fa69d294732fd140e63599038ac4309c49484f8dac423e349394f8586ae3e12c8dc75d0e52504a245d59509165b861dc85a72dc15ebea1797aeb2330e049df58b9a8f2597cb08827ea23f10d4aa3495386aa25522d7c4b50b5d1e1e88f89530f0d5feec5c8838adcb1bf483555cbb0e6249c7bd9408a93b3dcca4e52758e42129c93a51a58ce61d72807c5ed201d00ce1af86a50f3e069c37b8241234a5b943af803308e6428246cc6b30c32070c18e820b11b247bc8ce86f3036920f6ae5883ca01f1c6c06d906d201e5fea93fc5e1094e111c83680db0e4249fa7b3c36f1ece4b1a091c1233225645e19782f2a9570dbc1a794aab213171cc844ddf9bbe40cac13d2651fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x19c433d933f0ae215b453a84f332e215cc2528b509ba30d6c3be86791f72669c3ef99af0e461aa43164a75888210f46e8820c814b5a141ad80a5220a19c453a91bf20de1df439c821d294d29d60528671220a0754b42835b0bfa29d43a88dd91f721ce4311821d047e090c01a90ed0d7e570c8a58381336210dca5b91cd0ad9452e1ad975ea1db5a141ad823f040a66c26ecc35b070653fc391984b0d52528c1954a7586b61cd45b28733070643b410e83a528066702052c5fd32ca0754b42835b0bfa29d45b280a51f72586c8a58099336a54246ec832b29ea1d3c21a824123ca15b2a7ac35b2a1202643af86f70df606141d085f902f253ac8cf9853047a00c41a3843933520ad28a5c5fd030a075453a968516ca452ca15c74f3361452eb4283810bf205e40aa8a5b03aa29d42fe835b2a120cac0528b6503ae1d7ca0184e1043a426c39c81a50cf6090401b843f0b1e2cbccf7989a814b5a140ea8a7516ca0d6c2fe85f7070653fc42d87270e46612c19587df25a653f40d3875f04821384052942b0bee06142ec81790abe48425b2c35b0e6a0e0c1d2826b06560874a7a4a75ad0a0d6c2fe950916ca43b453a874f0d8e1bdcce2961b030a5a141ad85fd2a1229d41c08a5b2cd2452ca0759c58706612a5b2d6850bfa0d6ccad9509338266bcb0d818506b617e41c08a5b02f259a40aa8b65033a657acd7c3830e460614cd7984ab3830d6c39a84e50bee0e0c42d8ccf2bee41e2cdad8510cf667c2876c35b0e6a0e0c1d2826b040251927dccfb90cf243b2cd9ce1103ca39c2a32c21d28c966be8038684a81f503c69250e78236439acd4c58f0f552e6e99a8b9a84d71cd49c5826ab23b64741a449cd84320d6c4e652f5a11a4bd4cbc4b4f969e5d9c5484b818efe2e02b3ad675147556de32295b6b3230f5c339856ca1e316d487851ff9c2a47fc220597f868e04a484d5297a20e4a5acbdc53323960acacbbc5f7293d65ae220843b0c92420a8eed17923ba467abf7c4f906694a9605492a4a9b347fca6c933e8d871894361573b84861d6410e8bb8ac5707cc63840ed81da580cb155707a38a0842b65c4f90fdd5ae604d851cac57593c2b8501389e614ac8098092ac5319fcaf2452b806200b42955297b3521cca809c05900ba4a5a608c4f90f552fae3f1862c97cf13e48094be3a1b62faa5ecd14f0ad12f4621084232d952d46608860912523e0c5e88be7261267045a84bd1969e2f645e899af17c54e9e06a8a0c97cf2cbc541933517ce3e345e750dfb2d62d3a5ebd99117ad404e3f1984c9bd30844cda82089827426c8094b65841a25440ee4a758402673c1204685833e0832274c4750b810756b42835b0bfa4c640ea821912de0dfcbcd95e326be06142fc960309d2208434290a7211a306c40dc1790e5248aa342c94532ed13a61ad821926be25bc1bf96030bf2578c274881b128a1a14cbb96e52c5227367e989cd047d206e2fc837f211a5ba40bc4685928a5fbc2b444e986b608644b7837f2c0617e498c99f9128a65dc2b487d9288e3eec9d399e1047e00340d941d5ad0a0d6c2fe95090d0a165c0ea9171104e5d1427441d5ad0a0d6c2fe95090d0a165c2c885732d0a4c6418d8321064a206c98081d5001e0024b8383a131c5206e04c8a748d0b5a141ad85fd2a121a143cb968506b60c84192881b16ca5cec37d97450b6e16d45fc878b104a159c10e862d0cf61d5a5b2c68522e2656240dc7cf10351a16b42835b0bfa1a14a84476981aa035c5b246858d0a5a142fe83211bd21da40c284f30d620d6c9af93190bf20e0452d99c51826437a52dc013001a5844c7147698d0a37a4b4296e50d620c94190835b26be4c642fe99b314b617642fc83810ed21d5c86f87390d9a550a3b4c6eb0dee58a496999e310561da42e083490436113286fc7570e72437c31199e09bd35a14190868506b64d7c2fe8de90d4a1a6440f818506b617e41c099e32b8b67ec2b54de9864a0c841ad93192b8a18a431099b309e658ac2708de933ad58ae3ae8de98cf637a42fc8184ab8b67c427086fd0eae1ce4311821d048608fc06181b2a94f57141214c138dd658a43c6882a8d0b5a141ad85fd0d0a5422355d6b91c791a16b42835b26be4c642fe8325294e664c39a84e509ce1a1435581848d0b4fdcaae8c1332fe209434246abad0a0d6c1c085fd3326139498c873527ee139c192832126be1aacb0895d722c62514b15881f083a15b2b15c5f9336665ec21f83d921360d24b01964f0ad51aaeb4283810bf217f4cc984e709ca0c841ad935f02f2053c0aa9979018658ac40f86ab0d3e405ccf18566ac5717f4cc984e709ca5a1419283213366526420f91cb2c56667412059fd9c363a3c0f28de0b2f717e41dd83bd33c663c488b97d932f615aa40dc7d9103667f2d01c43933fe1102d00c7d9031e1af2cffc0312ddd67f6bdd8840982755749fb878c97af304c2d78bd6b3f7483c2b359f9aa32306a94fc21906b64a7c7e959f79bd2511acfad1cb0479626e513989b147d67ce27983ceb2cb54640c257efa4725fbacb1c6250c521af2c0ac1710309458602b9160accb0c94b324a5b8b2e529c07986b1336667c42528c1132c60e7c4948f83302a2994cb28a5ab02b0de4c0a59f18eba61a439c59ef98a208c4a4c54ed903e1d7a53ad9ef14ea01d4cf894ed14e2) (q (ReplayFast.packedGroup 6 0x42844fa89ef0b8a643c50350a1a14227e2980c1592c6942862e285df2e9a249c47f90a1126621c4ba589f513e6280c181839ca5eb02cca88528f8e36618a91bc38f017a02dc08498e2a14317e4a4f95190e26428290bc3610f4a21028f2c379313142762c8909d2bb1477626d9516a39b1b7c9de5179869e25b2876c3512c95437e8219272a143033c5b2509b8bc25e0a84cc5c732d141e6535830314b93efe2ef993e9f2f53dc3cf862c9bb300acaa34dd18b1e43aa4e0c9c901b62702609c9292131304633a856697af16a474349d990063ce24e3c0db138d233ec478e4a903710bc24347ad83e23782383d9b31bf515be01883ce89d3489c73d44758b8a233a02fc05f130d106ea32873283ab403c4c440a58cda4e1a02fd6850bfa0754052841b08ea017c3d681850dfa625c05d837f04320d6cbf480eb069260d4af8405f89d25a14052835b06fe5e6c23a841b043207542b7881b06560b540ea9685014a5e6c23a841b06b60dfc27482190ade17f440d832b0e0e033cbc38729274a4b4ccf395c7015e406c16c875f00c6017c252856d0ae64cba40dd79b06fe08641ad93dd229653ac9d2956d12ad1c1ebcd90a70e520dfc10c835b0ade65949699403065513a6b4280a508ea106cbcd837f043207541ad85f909d2033c0b889cd0dee5adc2b792d3274a1a6c1eb97870eba073ca1c84a5065615b4a7585732f12255a2b7d03d285e0caa274c37f214e206c846447588365a14052979b043207541ad85fd08ea625cb03839f0d0a0614c97945b0bf2119c23b954288eb17f40c2968506b60294bcd831f0efa08641bf85fd2c06106c0ea85f909d203a40b889cd0df61bac22683490b8211d42ec89e30ae2163ccba44e986b65e6c853908d03f607d4a1593ba883717f40c285fd2d0a0754052995908361eb41ad837f2f36116c2b7870713b22d3c2749786969f086416a44e982e25e6c8e084e913d527662fe968503aa0294cac841b0f5a15bc1ad837f08b6086408080c332391c1e2fe968503aa0294cac841b0f5a15bc0b885f92f360dfc10c835b32ea0b6499f456f82e217e48b8979b06fe08641ad832b229653aca1786f10e0608f4cce87070ade516cbec84fb232a15c41eb85a88f5b5e6c1bf90a7211a19f491595230309106ecac9685014a5e6c10c81d506b617f47df877d2c0e0c7c342818506b608641bf960322e217e40b8945b2bf21eb42b7923d0ae215accba83d70842163c20d862d167612d49fb87131e663cd479487fb169d15be2b797872ca65452342c31f06b60864b038fbf06fe429c84692f50cfa07d4afc94650c59116e10c950d08b511d618f821906b61db4b2795f712ae679c0fa856f2f0d116e10c89d933e90b4639199c481db1c8c31640a5814a5a140ea80ed05a2468c8b1809906b60e042fc91712a3205e4af88155233e45e4c2991dd2996472ca07957f0e06119423a83470b82304415a42d1a3460294168845b0cb31334cc9445bad0a0d6c1c080a50bfa075407682d114b6116c0b895d70dfa0e942fc94d90d0a2f5c279902f3326174c32c4bd78bfa04e42d48e8733da4874a83468581da27aa32cc46308ce0904c2e92170a610b46b42835b07020e9405280ed03aa296c22d95d702e2374491389eb0cb24c0403082d132bd196673d84e998fa386ca8381eb1d1e481ccc8923688b717e40bc949902aa66e2076c0a50d0a0e7c2fe80ed03090e7e37e95ce81db0294b42835b07020e9417c877d0bf2296c2fe995b0d0a3e5caeb84b5128a07541cf960301da39ec23284e881db304c1a4806301d90e7e8b88dd9026e55fc25a87350e22196459d80cf068e426c02b806300c20e7c86f845b046e39eccc68e8688b7077c73d845b0462119c23b820d0b821a8ccf1445b8c1224ac43683e91d0e109ca4085710f6e20549968cef00323a5c749845b1cb90e7e2b9996f0ada16bc1cf87b717ae249c7b98fb09f2f17e40bc815532f257bc061819d011a0ef4cc1803f205e026a6ecc85b20f22172342d1a32d0a0d6c3be80a503aa17f42fc8381074a656c3428dd10dfa1d5c3ad86a90d3a080ccf18f97048137462fe99e88d0b0d6ccad838114b617e43be86850e6a3ee4b0d86fd04fe57bca3c83490e72086c33d9343267d1a161ad838114b617e43be885b0fbe1f94803964f20f26674a3c95ef338a551c354868496c702345a8c3bd087919661dd8703033e1abc32c40a5ad0a029497c89ef0b5e281a53ad9fd13d50806b65856c834f035c06a8b62814b0754b42835b014a03ccaeb8201213e069c53a8671235257ca53ad68503aa029407995d70402069c39a85fd06b6605484f91630bf229d46e891bf16a21d3c12190a1043a06cc310873896a31cd4cf8867916a137462fe968506b6075405280f32bae427c1c0981514ea08040d38735074a458c2fc9611019e1c4caf88fb916a212943a782432142426c15180632e8a15b42b98609124e23fc5b2968f32ce2b025b2c5df251d2d4639a875f33e21bdc33d857133e610f20d3c3810bf20d6c837885b0fbe1f945b295f125a61c8c85081a7338929d607985f909c248e499f8679252e67c4cd1875e84035a1405280f30702575cb08835b074a427c53a80570402665253ac0a52bae5a14079909f0bfa0d6ccad83810efa25148e283a50bf258440ea8dd1247a586cb3494790e72) (ReplayFast.packedGroup 6 0x54b4ba58219246e0e2c073952302aa5464aa68f9925961cb40bd8159065252c2a96c5c513ea4d26500990d140d427600381450716039ca918155029e05eca8c93c7028217144fa934913da0d3ca9685df3056559c499909d10e227cc503976727ce603438982f913e209a41b083472bf954b61a785df305624cc43880d8a69308647fe92c52a9a098c3898f99036e5b345419349152952c6c258eb32b6e067c08a8212a4cf055c9335317aa32055caf982572a594a560d08212a4cf0c6498b4a53867e52c22d9c08f022d001e4f480072345117e4f6976313e9001e00385b308be46b23a2c64f0ca65cc222fd319028a2aec1c685f70bc61714529860708be24b44959053309e3f5c4a5886d10b61c4c3968a0305f228043db99c524ce0c7c90b86d50e8a1a344f5526793f64a544f85047b27e28f2529c14515760d6c10c96530e5a6714b6599e68b670514cec800681b3280c4fa848d13e5001e8d68007140e2aec06c89271ee621343db814506fe558c1a08347125a252c2fe85b314a65e0cbbf83a52906165c41484df13ee28044f5868f1e51294e1bf956304323dcc4268a531402280c36f87bf0e9627ccae989ea94a74b2452945b386fe558c10c85e308bf559c4f640d98bc6171455d8606800f46b400391a2816b12fcc9f4007828a0dfc003896f016a57641ae977f24a2281c4b789ed094e0dec2e2904716fa1c4c067978504ce401424d89f12f1227aa05aca072a820512003d7f7140e4a3c29a89ed094e0dec1ae950106fe178c2e28607208e499c5be892712521c4c33280cf1ef6558c47e82672b360884025966f088e1c7406c8a0313f616cc3df87b909de001c0a4845f112202d443157f7940e55062f19541094e559ec9f8a04aa8327b41bf85e30432558c493982a976b1ca4ab34b9386de5502446cbb5111a2e4aa41cf731ef6566cac181412905425e1c29096acdf41d4b3781cf038e0caa8a2c72922895fd60e88266afd7099c086875cafb7038407280149bd70c5c8fb4b559bd62d52bc4c18d1bf14a3e1ae950106fe0864ba2972f1fde1becbc48bf904064a3a380d47328061c047ca942f258a0394bf957898df6500abc1c31b24990efe1df852eaebf0864cf399549f0b1c6c7c25725ae4a1802ba6d5430029212e2f0904310952d2636f8b48a70f022410652cf8f3653dc9a9832114b64ce435987d910593efe7df968ea4eb131c9678e1ea1430d5cc134145828a27e27dfd639165d2d9641d86d523b905162538145270e2d9402f8fbe96cb4e1c850974d0bf22d9406b898696cb49d42ef982b20a6249c3898b64a4eb49d4503574da3464e1e9c390a12e2705ec4f44b6591fe2d929c3d38713dd52163db9484ad97044c73d557994424b7c50553db84824a3e089875e9a2f39d4c0f8d168da31b442264b7f8f5204d4abc4ab18112045a14bc6db0dbe295a0a2c297028a12e44fb4a5b86ba1e6c9a9949b277e0c841a19534828b051414b90a1156258e452d91e516fe67aa558c4a7052e296c558814516fe5baa558ca610b0e29aa52dc4a713de42840a28a5b00be0324558971313dd296e30489271ef605ecb898a5aa3cb2ad42c08aca97b32f642b351458d361d7214bc4a7052e017c0a280c9156227bc5bfc5c523c92ac667797f513710a5e0a290a1052e136c73d4a5ba0da288a14bc17b052d1b463688348852f171414b84e1924e177cc1542979ee63dec14b906d24e6288a14bca0d14d24f6c537426ba28a2ac42c18aaa828b129c85093190bee613c2fe826b0b52171414b84e11e4206148a28144852f17f42d490a102f60a5c743426b94b642842fe826b03090a5e2ef96790c0e249c7bd928f20da2dfa135c2970bee0e0c42d87df20a619e4c27931906ba136c13542978bee0e0c42d87df20a619e414b82d1267263ea14bc5f70706216c3ef90530cf2613c98c835d04d709ac88386230d9e5cc43d88349052e0a64149947aa51f287c8368a6a94b70fa40a2c4a7214217dc8298713309e4c642e281450bbe181c49388ff16ca05ec52d98a0828b428483790070bee0e0c42d87b720a61c4cc27931906ba17f43048927125623fc436814502f613943a7973129fe1dcc17c881313462d9452dc0d713dd05160b285f70706216c29a8e291e4205ec2ac855514b60aec6e08f012bae19bc09c81450236360a4e0c4a9251d1da63b489c0a4eb0de493a56b78b8a643ab25d3c7314d58d632898868a1b1774286461f80a2187a5b2c4a716c92776d0086c093b712d44ed42a7896a277214ac2a70529587e31399529bb70c846ed56078aea5f6aafcc5df321524e61c98938abe70df4c5848538cf2214aaf8c34d2c3d2dee1b68b7a9fdf0d8c7f755d9a9365ffaa8ac05f13f9544620c98c2820f015c083541183f65042a84c3852fed4f7e1c293de9fab18fc7ea424d869e0932286c5c30a1953f636397eaa6f70db49bd44958aea125230fc66d0c3d04c60128130a9eb3d9492c54d9895a2aa2a51c5c72945527ec73949ea9470d4482e549f86c20ebc99b85b710821bcc99c92bb228542864fc84a72141520696f8a46875f0d8499b8842875b129c54c4007875e0eb400350a1a14246b2371c36b0dc550e64998871265950ae36d983aa777086c10e844ca70f1714997c37733a13efe5208fbf14d91b8e371983aa65b0dacaa050a193f2))) (q (ReplayFast.packedGroup 6 0x6760c183870bea0d8c2e888450dde210c32682191f26585481e87b12ef609e4bdd80e902e2516c0e7844d04ca144428a90590ce219ecc3082f309c60cbc046843e8003066c1b185d1108a210c3268225033a4c04140907513f60b5472e94272366540ccff92232f5a0f3c1f491d718fa37846778017065a077c000819285ab0b54725983f1ad6141474386151cf613044c342d592a208e639a871b1d2d06760c185f506c6174442286ef1086193410c838b2c2a444cbdd97f301d2251422685c1024e62ac13f94cb20ea0a4ca6a9503033a61842c98e4b1cf612ec5f7419d8c2a138ccc883d7087d066e1b185d1108a210c0cd819d095239ea0cec64d0c1e13649eb83c7277614520cdc19b033a190c1b185d1108a2f4c19781df05aa03e41128e5d1cf6115c25d8109021e08e46928c7d2126378216ac19d0c860cbc1b185d1108a1b5430a860f09b20454086873505aa072cb1b8a5f14d629bc530868b1b590b561b188450dde210cbdd90772776113416a800f2c6e0f8c30e8a608c8705f41b185d1108a210c3268225050241d489d82a5054635ac6f0802520f203e472e8643115221ec36d8e7b08ae12ec084810f1a4a31f40218078a27719345e995032366488c8eb4bd38db608b607c82251cba392c73d8457097608b236dc61509b2045439a8e5d18fa3a5c743840717a506761b185d1108a210c3268219070a3e4cae491132c2a0384072810d02125eec3d88279304608f40e78015227609940ce9059322d066e98086db02fa0d8c2e888451086193483a819b20f3509ca8199ff2f5a0f3c26c821b201f045c1c8c00901ed066e1b185d11086211483a817d0db60e440cd983f05265854051900f08af397467784571cf5403e30a84d9022a2d5ecf68e8683370d8c2e8819b1089254683c8a5e8db74c0410c83630ba2211437788430c9a41d499b95030db6066e72e819b1c951b6e10c832d05463e640e38109021e2544133419b81f208940cd8e7b0976115c677822d8212043c11c8d2518fa378402199868337185426c81151d0e2fbc2038c7c80ab034c1b185d1108a1bbc421864d2f9a0d142f9819b0c323074bde91150136540c42b867d0ce219ec3fc8e5d1c363a6c6b58e8f1cda18d42c583ef00aa3a1cc4f8e4a83371744954818306c6630496689ef2602066c1968e4b201e2d5a0cdc3630ba2211437797cd068a210c99b8f990336042408789512f221a04b1b40d393fe27e411680d30e1a281450086db030203246818947930e02cc4f640d381a627e2198c17f142d034e5008ff9128e28140c080d313de50b44c340d3940e27bc4c3905701a61c4c19849479ff228141bf821925da558c4b595f5128e1b6c0c0979b130e27c42608321063e280c3a589eaa5db05940c08a072f3608641bf835b20ae5f54c22872d0e5e0b643b6862d33ce5f9cafb99452ec108b650289ff045a27e2931c36b2fc508b693189f5045a28041a892f725da4c6e0be89e8a5db25dc4389698a51327cc50192b1263627f2116c9f914020d4497b897710e240cc976822d251227ba116c987045a27b2944d7b9130e08641a892f712ee21c4944839d0e2657fc62b8938a5db1b6c2e5886b06d227ca96ec7d52f21498e5038a01140a56144fa50bd95a22b84a698a92a1531a9419181a32151088e91e82230fe53dc697685bb0fae0c6cb2390bd07061c9c39587232bb64d7c7b898f531e633cc19f946b263a498c96e808f0b410a263208288ab6f0a9cbaa52178b8e58ba291d8e7075e1884291500d8fc24fec99c92168a471c9c29146cbab321e9c36582af046e4032828c3730f824142a52c21f0029296e52d8184a16f22ec85b540b9efa45e2849c043212548b6066923d0cf217ec1ae8381297a5504b8e994b220e0874a3c9731245a597a9edc0cd0e4e1c8c91e86fb2e8a5294c7c876527b61ec2111c0cd0e464f1c91e838f0eca1db4ba283490446502cadb546984e60e243eb90bd28d20c5c46a87230e4e63cc2d092629bb70d843cd9353062e09cc37986e72a6a1f6cc9b4a5bac7658e44b7879b0642376c52d92230d6620d42d08bd12d7d5cae1a083a4828f22744c18146aa7b54f49fd54f586c653d2b6dc38f31520aeab37c38f043251cc0738f930576644c13154f584e651e4a7a53db8caa191c9ed565386be4fa2019c33b0dee1a943af9421022600cab25c72b2f2558cebd795f3814e088cadbd011057556ae3b69844aacf177cc84554186be1e6c9a987970dde5f12a52d74531ce48f40668679266d4aae1c6947304320d7cb9992ab01c24b149b19680a65f129c99741f583ea4a72174c21906b60e0c39594a510b2592c1749844a9eb09cc1c4831529e954b609a81332aa6037c15d54f5a5324cdc3f381cb206d52c633c97ae9f6309cc1c3961504360d7ca3c8fb0a3df0c740e191ef2c66492cc7795d0a8ef4d4c3cd9534a04f073cbc34fb1862e1e6ca3b95a10fb6554c813453f888e1c5c29f8fb0a59750bc9d2526390660bc417786b30d3251aa003c00713f11ffe1a8836f0bc21ffc931982111be3dcc7c198e52db548de2e3972aa13b1c5c862448da9ea123203dc04300f505162b285571055001e003805f01b303244f695ab130d001e253909d000e0514073817b2a3254b491b85df305624cc438931b13ea27b41a780d8a46f0514003817b213a) (q (ReplayFast.packedGroup 6 0x24e64f9830113d524062f7835126aa4dec7d589f311ba050c38989fd33aa16543e7948291770d4413c838511762ffc17c896b2c5e1b543ad8713274a43140a0827a9193173429648c7a58a09020a3c147256122ee5ff9798872b07544428a0306620e1445d839503aa22142e5836f06a208644f585eb061a3eac43598750e261b544f8946f04d122ee1ca81d5110a261c45d8331140522ee1b782192bfe492c36dc713019e543a1cac17d13d24abcc018a05140e17bc36d839517fe2374c038f9312711b6e2f794bf072b280c19cd25b13e5067e0cf89f884f31a94129c6f70ebd067e0cf89f4849f1b6c553419f93fe000406c89cd13de067c7c692af295a26920cfc9ef3016067c67c92af140a0d441278279140e0dacbdc974b247a03344fe87b70e26035c2f2825317be0ce448089eb13e623249484279849e282451185f32f7203cc06b8a1130d65132127c36b134e26244c597b9247a03344c987b70e260c040dc839511ba22ec463824e833f27bc530819f19f23e341b792af134a26242e589af094a135c4cb84470bd61c84939926f12fa26044c280cf1f063f74438849d1b5a0f4c13c8992935f4abc4d2835118ca1b544d794a912d529860cf8cf90d664abc0b285ef1eea29b44c785cb17a6129426b80f314c2111ca4380d51136354c30a8fdd1aa20fe424f4bd398ca336c36a871317dd067e67c980b03062f4c26b8a070d665ee419d90070dee067c1208dd904192f4e5e98c649b5b0d4441d883927ce1b543b993b7334133e667c89ef1f1a261a67cc9ef255e33e450289871406172c1b599bf2066281c4fd88e313d617ccc02888713ee01d49fc4d1f86022a4267cc9ef255e0dac50285cb14064fac4359875337e1dcc36a89f1277227ea678c7132e1527364ff8001139a036266bca3d06022a4a5e9c6f717a52fbe7d9962e97a7281c19d89e896af3dd44f749cda6364abc50297df13dd0cc619889f293834fec0b141d5a55e281206cc9ff0002075406c89f89333135c93d48e1acb24722198c5eb24b5036619880d891b31e4c99c433193f227d419889ec898313041ef47b59ffe240c3af4331910a0dbc198987b14090cc6442817d0ba20cc4bba89e913fa18644f894d313e623644f5818d0f6a58f2198c885140605f44f485d106de13742f788e10662033cb57938091c30d3c26e89f1029657a418488e113fa3eac43685f130461c4c30b89fb0eba15cc3bf9742910b600c503433186c2210c42287a50f264e9499c875d0cee099a0eac1d51332292c54c8a63110a0cc24ccc9ef13da261c4429537140d221644289f891a3302c526488593ea27bc0c180cd0e2627b41b5898725ea035c85b888484a7111c06b84ab0bca094a198d4ab158107564ff81d502fa0cc454c8a4b14c6234450b433193de27d419897df141507564ff817d13fe00040ea89e913de27b4c418a0683ab075450298e70ba213744f883af0e4e4694bc841d5940a26644fa89ed13de07544f94999b1ce13742e881630fc21f9c9fd9339329d2546b2c929e85d36764174494184320dfc1ad86fb1fde4a3cba29501139a452cafb8bf92cda48ba473c2d125f1219e1a788e68663172c931424da0da036c44e824c83ab0dac17d827110ce45e2069d8a92c2900064ff80d3000228040c0894112a224bc0ea8a6315822664a16833083ab25044a8892f0e6a06044a08951125e05fc07981d52c8a035c68f41d583aa263a4a8cdef261619341ae85d103020dfc10c979b2c2a444c0bf82932fe6651481f96592cd24a7a4a0c9f908bf060406c400181a6000450089f513f227b422f89ef265a238c4a589c088bf27d44fc845f01b112a617d89f288bf05f425487f913d2117c46e8f7b0dde281cbdc9288895312a43778a068f6b0db419e834b0682641c1cd46efa05a27b2254c9f9071a48ec988872d31820d841a08a0309521bbc98d85d1128e03240c18cfb0c2a33fc3da8cf1065259448378cd713fa63dc406c53b19ed1ed60ac880d27f6617c68046ef82ca060c377832f1272392a377c4a9260239ec086924a8db73dd452f4643b3ba2652000ca01000227e2307c3cb00160024900458b9dae3c6c2038caa89b30cbc84b832c89835edc16a4457932a268c4d395e9132108e67198a2e845b08641c2996c80ab1c6c38b8a6e8003034c1b185d1108a1bbc4218055000230749b9822d08ae08e225dd6c124d65fb211cc7f90daa193406985d109760f1ccff92230b3e662cc3087350472104c38d8e671d1631e44a08ddc8977034c2e884c130c2167c25d44c181a6186404d87f90c2a138ccc58d6b1cba3a1c2c58e8e88af060c2e893732f7a0d8c60e8619108a1bbc421864d04320e2cb0a838b043217d4bf980e902e211342e0812704fe13fc3ed81cf0b2a15b433d8fc2845b17441b18c1d108a210c326817d045a115c1e399ff2f5a0f3c26c800b201d115e11685d12f7a1b6c25d859f08ae067225dc9f7097639ea116c5d126e65ef41b18c1d0c32211437788430c9a0864a8184c1045a19342cf998b033a53f4d01810b0d06099a116c22d08af043c22b422d86c6307404d884516ae634c11644c18c2a136408a810d13ee187416ac67b200a099a000c0d300aa000211cca5f25b229ba0cec4430cea10ea0cdccf912721ed41858aa28003066c000819d047227ba13cd51913f9) (ReplayFast.packedGroup 6 0x524c4f544b986d621049f5968f000e27e45028a0713fa0d4495085e108be15f44be898313d63e0c46d92170c021b5425284b90ebe1ad44fb48e38ff21ffc568819f0afa5b9a420cb0706d60e6c46e8f73048b49cc5034033ae3209140198841262a280a420c03310825ab4854836b160a2d1c99685df0e3612cc471906112962f7c84c4841a1520d843cd8841019a5524c7550a9af62088a7d8c4bd320500ce0198a050b8e28049b890329f0b27b47c28a0080673ec40198a029f633ec450194bd067648f485489f9140a27b449c90ec9f633ec450151cd829a46528c2c38f2a3265dca5787e902ae667c18a91c09f6b17ec817844b089213ccce592bb31b66724bec813523093ec626a8ddf86761a94180c6f50ebd0916b8c8ddf140e09141808a030bc2665c7d8800713f21b6c50089fd0b8a12f438c93bd10961b542ba959913f50916180949b15be5b14a4d909906d60914b5b8abc848b1bec8dd96c529360d8406085d71f46523c26a928123d65084a49947d30921e4ca8582a309120d1410e83cd048a16fc8ed869b158e4f5a584d7250e8d0c061808a06908f175c7f18b0916961b5499688e309661c6c7da43018602211c2f096ad1ece2d1a423c3610f36211c2f089f913da280425e91cc908f211c36a93f8a5734ae450053f986d64ae4a558b0286030c04a558b048603376cb38879b000e4d4c4f689f313fa1b541a7821724ba0c0444a897d13d60be445b86b32b9a08a2611c71b1845377e6ef8a06a7db037c08b94cd02f1377e9db97191bbe5adc4fc4ddf940a377c50093eb86be1bf426a9281043a233646687390ce21d7a9edc0072d6e2ae29ebd99b238d4ee62e385730aea15ec4fd97fb13ed4ede4f694ab140d4e9e52596b714b14dee3e0972ca6e712ccc8a533b8f7a4f02991c5fd20ea4c762d18ac71e414c6e01590b0a133170c59c4ad5ad1e280c3ff8a0486030c0444a478786de171cbac90990aea12fc3c347c38fa256fa3c3c3510bba0e6c9f5983b11ba3dcc31c8ad5109e1f0c3c35315871e550297ac7c515a94bbe26a80c10dfa5f5ca4752ed844a3a4c977963ea5b31f9c3f0934f251d4b4639588d533b21d743ab94292b02135438752cd89aa06b2954d2ef248e1d5a163c27103724ac40a182c6a5231124abd528f890e40ec1e0986ea4f74a2493d5193867e464a944d28933be162a944c3ff081610346484cab995649b41fc8c9aa4f75c04654526f80760f2a931ccb71e6e07ac715522fa8925bba1c8c00b072148a604580850029476eb0a91db04364d0a8edc12901be05e28d2d22920e608fc1208345234946ee05e9404a36746ec17651a5821205e28bcc345043a612a8adc6790c5944ee00481369203042412142238a460d8406689010e4e088a895c5d70df220fc3c5948d067a577cc7391152a2618b242cc6f931ce5234c7c833d0e4e21643398754a2270b541f150b781c24cea849c33f300141e670d915b1d354066999833d20314126aa190d8a03351f424390e910b5265e395899711aa19cc34097eaa01f175c37c84d52bbe632c41f500da1b236b27f6d56f216a121a7e2d1ab0c264ad27e1c4cf090d3e36190837d04e63e327d9c08f099e045a7c6c35d2efe51da733cfbd24ad1e9e3d3955c9bbb08847e24dd986c255226d6c48709120f0c683c44b002933e667c86ed0dfe66f495d879331d133e62eb96df27da5a8c3d2872f1a0d1e8e3d1997c8db30e34aef86d9046a0cfc67c93fd2e2218b267cc78b20911b66313872f0db133c637f96a297df16d40bc4bdf9fda56625e9d12b05ed29861a189cd868e09dcbf94997b1ce235498a85b502752566a05906c92036374a4f4523b1ce148c85f87e7201922ee0c68ddc912b0dbcb264885a93a520a435c3892c1d1c7e44a92b08e3b035c9d346e193d2050c4f945cb86ae27b226ec35513e1127e1b793232541117e1868934888f217442d92350cf24e2c3f9854d268d0e561b097cc81b3639c9ed971d2479000600089ff01b2117c4fc817f09ba5e6c0c085cb13d25e6c17c818104320dfcc01835b140e1b844b795e30e3a27cc2f7839513e2111ca0480d512c6226c4fe8fdd0be21654b018bdf093e1c4c1e899f68e3b06044c346e1b0060604503898713e655d450145cb84320dfc1ad975f328a59b226ec9f9030205fc2e58b5709b9172e2e58ff88db727cc3e289fc8b9727bc503839520ae111c2f68cf089bb28347c6898888bf27e406c845f13fd12ae36a930a872b12ac4c342fb94aa1ef452741d594061ef44fe419f95ba1ef456840d993fe000406c819f13ea27e410c92af072a1374442836f1176075450285cb05f61b6c1c586e127ba0d7ca1793a523b61b5443546e1935e0c9c72546db931228242558e7b09ae0264a448a1485f74abc502821905720e147c982fb060f27ac18389f085f717ac22383510b960dbc3fc83991f56237446f87130e3a1c7c7b988ff1f0650c413492d12c5e528404c80cf0ec61b54370875b094a127c17d89eb291227da17dc99711e60f4c4ac41d5910a0dbc10c81d50b961b6c2f589f312020bec0c1838b139a64c44f849cd8dd64f344f8490186a24f9c7d588df0e263e0cc16947e8db708648f795ff24961b6c4c448bbb01613761ca817d03aa172c44289e909ba2f4c45d8939120126be4d78301203126be515830714e1)))) (q (q (ReplayFast.packedGroup 6 0x249c7bd940593d2414695889f29f1b189431087f696fb00cc4f7816d228e17fcba48f8d259e2df44f44fbf956a534c5434f8dace258e47df90512c8e3e32828cb2d2c0e15d449390511ee62874a5c8a228bff451c8df85fea7f3249c9268a06a77b4b3c9de52438e3a490a9f5c6052e1246c49ec8abc965b2cb450c505186ee17743028dcb124e050c7b98a8f29722a522ffc16d27b605b401989e913e64ac40a18f7b124e49f49de85ad0b8e17fc8288adca7b714d49ebd07532b94ef6b848a02a5cf489c93ec5dd24fa181c2e38adc8a47148ca4d8ddb2f6248de54294d3154d148e551852320ea2a6a291c5c329823ec45428523154d46ee50992b1150945e65648ac5246e293259eca8929a62b02596ca8b29a62b2a4dbc0c128cd05b60b689fc9357532470d47db936e26c44d590a1136905b64f79147265e05b43ed8f75140d1f6e003835907064c642fb905329fe45e416886f5234a46ec8c2416d93de1f6c0b68f750f062b6a0b6c0db000e0ddc2f1816d113a260c59692e7000e59c459e87a724e65baa59ecf7532dd2cb62f1837702da22744c18f7b124e4ef49ac8609167a49cc3d38b2d09862d2a3edd3d70fb6171c5bed7cf14011f6e00385f72fba0ddc5be84f30ba666043ed857301b64ef23edc4f30bee672c95d87db2ae14ef62f1816d1ef6249c9de860896fb001c2fb97dd16f94f5e00385f72fba1c625becb3b06ee036c5be93bd89662b629ddc03323450a66abf82992ab94ede905862ca6f7385463094572b212ba65718ae8a6e31d6c3ae933b8d324d3a997c03313d14cae9a7860a9f0b282c5108a191f0a288a3ffc7ff16812f662e2932e96873fcc5ec47ff967e1ffc5a1517986be545494080c1284245e298ad7070eb94b9e7ba8ae0a59f171c5024b3d8b863dd459e52c78b8627ea95cc7230c5a4356352875e9c3f1334aae83b90f2a4cac86a4ae58b862b92575c5c716812b8e5718e1f15d54a5e4208b3ea517170c59b52618966182285cc3510b8e15d485c4a5bace24b3c52d5217a452045a8f5d06f28d1476e0a18dcca28f00cc8d6512b86c2523286ad34f316d25964b28814a0f31c5c4924033806627ba7c2c3571f09410ea03821d317100ce01989f08cc33b9c79e8dff0cc23c227edc20b05ce599a592c81d2b7a168258fcda51cda150c74d4afdb1ee23a49ff431395fa2c82019c0331f160c4a57ecb2515fa2c7458f8e1f1fb6581a49fc6a728bd0ed62df83b48d9f0454ac9469783465a4232cca0513da49d450043138626261a1dac5d32dc214c2189c697247a5a14367805f019a19e4c8c835920862e3418987f30ed64354a8a8659076a19be2be8a02876b17f434b968532321b3c1ac805f208642a491e80cd0cf217ec5c6831328521c8c1c797af2776421c2ec968f21aa0be4cad95150bba1814495886d0a0248f406686790bf650a48218723210e1fcc3b0838f2f5e0d1c39d98f70f6e41e474c8e6d1d0e19bc2d385130a320fa415a8d6b1cba06941da912b102a31f40f5893e8cb3017ccae86590ae6556c8ae46598bfa3a1c32c85a68d9f451c003991906b20e3c066923d0cf25ebc36791bf2be5451e2fd97dd0e320d64c8c923d019a46fc391914723b648f4066872325760d642fd838f23760e928edc359323248f406691bf0e46451c95d86f5234a46128ddc5d3205e13cc3d483c1288a23b429851a5899a63ea8c2c5fd0b5209ac74351478cf20e3cb19512ba2c6507a876c0c919f6251c4fc5043871e033491e938b0cf20874bd74e43954a2a6c5238e4315453ed62be8aa293af1f044eb4fb18afa4cea34bc0330d2e3e2e0bd89f4962b1ef458a4f858bc2609a34bc033140e27d434b85e1130e3e1400389f913fa171425f99191406534442090429f0b17842eb971f243e2804501928b2f16131c36a89832b32236c97389fa9d1b1ef44d146978d2e2a9c2d789948d2f646434b4dd98aea27ea34bca070d2e017c4f68f8b130d1a5e5018a0503aa210434b49d38f7a1f144e949b3936626dc70f89aa97bf49745424b058aea2b2a4b6c30326f5238e1e183c13201212e91e85d709aa44acaf588590df21d94ca787b08fb71ccc33d8566806700cc4f8458381821bf4b5e948e806700cc4f744b9a32a04cc092914684474f4ca3687da80675c64019822309720e3c2c1800711c627e44208a0113fa171425e85dd0c0224cc438884b13da5b54930830313d653d44f9484b897a212a471c583044612e4066871313f228047d88a04909750e493e45838b06376425c484789662cda420c57d13f9160e25c82230b061c667c28a048b0703041af923d019a19e494b422386d612e43fc82230b06177c50289fd0b8e0d442be905e8b071fe4111836b000e135400385830bbe461450289f30606528a2c1c5730b063ed44fd44b98ff212e44209075108e001c5638a07165e075450089f90e3212f44254847897221041b0836b22e2211c82686d52571210625c87f9276e5b144208007165e2b1c50396e70f7a4f6a420d3b709721bec8dd96c506c21fe42fe80c10bae3e8ca4784d5250251f42438489292650843c991a52a1648741518345043a16fc31691db0d36168cb9d8e8c897312e4420968f000e0dac4718ac115c250ac56d4841897221040608a05140e28041a885e1258e25f44c28f8310e2485c4b686d5061a) (q (ReplayFast.packedGroup 6 0xd8429a838b0bae413442186ed28421e4c99b8f0907aa54ec0bc8dc50a863d1c4298fe287ab11948b3410386b20a040b6838b02f60e942fe81030432500ca75823d283213a2081c7db06b20a040b6838b0cb205c407580cf02f60e9401185fd07aa4654a2d92e7244e280c494892d0afa221c08180af09161e9a081c1030cd5122e29a8e870b4e0f0c2e9813509165d442428dad2522246a245c13507160a8c14781ab0916424438447dba7b6008a32cc359050205b41c5817b074a46fc01185350cb248f415d87a520065f0ca1494c72022616ca5a81b1018a3144a4c898a8cb30d64140816d071605ec1d286590fb6086484690a7280650bc7dd93648fb70a9c2fe87a789ca43b232cc28102da0e2c1ac83a50cb20864a018703285e5fca32cc7a702f6008c9738a03125215f432c866b9f0626ca1eac535158e0f5433547a782f6008c29a85fd20ea168c56395b7004614d483a8ac70bfa168c8df87f106b20a040b6838b02f60e942eb904d10861bb415193370f4e489c7a38f211b8a150c27394191e120fa47fa867b083e48223d3c3590bae210c82680230a6a41d40bd817522ae119491393228d970d8436599d28f4b0d1c13996da8cd7581c42386088b53514cad14479834256748eb443595ee2bccafc8aec8533616cad18053868e62a2011c9fd0b520a040b6802306b217f40bd85f9000e10d42e99501320a46fc14c80e901d605c402991950132516c09a8b4b07863fac3d4879505464e9401f84790eba3f448c6933e88f3119c28842998ba617e41c595230532055404c954d043e40bcc71813507863fac3d4879505464e9401f826708ce184c3ae4435804616a40bd80072e3e10d402f85df1cf612d43ed443596fa001c2fe84cd17ad109e2669184804716a40bd87ff13fa54542d4828102da008c21a847901d203ac213805313b6641404c828102da03a407580530d823ca40b8919528b60f0c98f8b2b145e1a34557449789e6174c908844911c511e621a85f9089e16a41ac828102da0e2c2fe952308f20a64c8280990d82276c8178cb31e52352c225804331c6005c5a583c33032155c7198edf1e6a3c0431a83b30cd643d223cc0232a2a109e5be9227084d10d60119515050205b42fe84a508f203a407584e7086a014e2c7957f1696014a23cc0230b520d64140816d0bfa11e4273829989e60e2ca91814f02aa17e42c782992aba2d2cce590910f2a18b4a218de488f35454252843596fa109e30483d592523e0c32c89a51406266c2e592648403112cc714023804613a2029c1330029008e140816d0b52175c1ac85f9089e0e2c2fe802300a6139c1f487a710864c143d287930dda119423884790c5a17048a3865b07ae13acc71801716fa3b9c6a88f09009e125c1ea85df237a23dc2e18df680a70a040b6838b0046548c2d485d706b2154c232904c804717f4140816d09ce1e9c1f480eb01d216a498b85d731aa17e4227842716fa4c14376847108f2446c1d78ee719fe3714100865b07ae008c79e8f0900a64e42100d991202e08042b444278bfa0a040b684e70bae0d642fc838b084e10d4421930508ca11e4aa1945b074a0a94151803e8b5316a43ffc00713f916a6140816d2d0a16a407384d51102220c9e387fe910713541b086f92a621e943c993a52e22099c3ac8677266d2206073838b2a4654640aa814f21b2451c08b98e3011200bc016832d23ae55322d4d685110622042d487ff95d61ffc54e542181ce0e2c7fa92b5283f098c7de8fbb0cf646daa05c3b9115d4d9e073838b04320d7cbc980c1285e0ec28becec12af52fa61dc914720e2121c224917d2af61c2448d86210c8a04d409996cf2aa65332457c4cf0b7a43c4242810f1d8210f432287088b530a040b680e701f20e2c0b282490bf2001ca91951902aa053c86c914731c64d8c2d48b4b17d22ac419693670aca3f7c15f826b2cea0f5c1de92291c2a469c24342bf9aa233fc7a38e2d057e027c026866d115e07029b3d36704d6459a5f4c4cf230916a6140816d000e43649b191470bfa155c5f48ab10b514d8e10c835f26c516a686c93670b5240bc2e9900d026a0f0c224957b1fd54d9e1de9229090e556421e4be9800e17f408a84cf0b52174c09a83c31fd600fc15181a10d8238cc5958be91c952206b42828102da22044fe51679aa23c242488f209fc3133c8ae8e869be35174131488181ce0aec91e9041019a1cb41c58249000e15642af92bb02aa053c227862f339643648a398e3002e0f140d5888104d6133c914843a910348f415d855901f20594c6b8d5119fe3b9c6ff804f013e03744408fe1076637c471a861c9107220c4fe4fe38d024ad257ec06715f9220e1b0828102da5a14073838b000e548c2eb8155029e41d47f190d910861bb499b914731c6220c2b9826b099e022c1de819c91070e2c07380072a46053c0aa90d9228e638c2fe816511064d9c6a891671e414d9e003814f02aa43642fe85a90116045a441c4cf0b52354467f809f1105459e24984911e8219ec78448839aa2196c07c8249022a133c23882d519721874784804311064d9a8a3c21f22cd2df66428a02969713ccacb4a5b89662d2a50ac4b5134d17fe0a18a2a82db451c0b685dd006617f42ff83212e922df452d91bf259e502cb038605165a15cc2bd87a1106a1ac47df8a14a817) (ReplayFast.packedGroup 6 0x3aec4a68e2c91073144b824881ab42568a36dc5fd0b421b6c5598a97149259f4557487f945e6224543469f8d3e495433b826c90a7149c556480980760ad23edd85b20e61e9e0d882b48db75b042bd8ac2892b2ab4555849515691a8e26786b7011e4e547d94659948a497452c456597be2a9a293c5750af62aaa245c05320620ac21ead54d0a220d1cad040c78716548c0aa814f0aca14441de843e813f43c40bc40238a6a1fc4335809e80330a040b68019278e031c0bd8023091641d41ea4427871608649ee835f25965e4a1eaca0715aa27d20a9ce7b2b12349204fc5fd0b462b1c7a34023818e05ec140816d0032008c29a97e92256135424592cf277a24a47c1809f1d0e15f47da915d15ba5ab4bfd409f850205b406380e702a601e424580190046177429a85fd0ae60f542d3407980f2027a1eac5d30772146427a87950a625a343db8625239a135489597e902f6039c9e3838b28ae0f540bc85bd20e2043c86c81cd00d6099c210871318a2611c57c43d5a00625a46f8415380320a040b693c7004614d42fe87f10a4e0f52063c28102da00649e380230a6a0e2c2fe818906b264148df83a50fe2109c32c968f32ba5a3425a927d0d4624a410c93dd2296116ca7588fd2fe64e9436a92d312ae03a40b89521202a02bc063803702a6118421f8ac115122af42b9909a8d47032429a87f113f2251c682866ba146280a32cc5fd20ea25042d18ac7019227e44a38cfe884f008c140816d00324f1c2fe8189237e14d43f8828102da17f42138527ad1a14648ae851b8b4e3a1a213c5350fe217f42d18ac7084e3d1c79086db142914662669145269e4694ca84511a94a5532274c7292fe912d625a91f4876b016c04843ab868e1a5c8db407b9c2a479c5e24019850205b400c990500f60a660739684838337042a18f0082070714043806a80f70a040b68019320a008c2ee8535071617f40c4807b057605e4a10809f0fe2040c83a91952d1a054c0e0804f04320d7cbc983b127324b120e0c5b507164d9ca0541538a6a17f40e041038a6a17f42d18ac71d09027e18a95d080f717f4140816d003264140c480f903be008c29a817500f24044245850120ea040c066923d2cde1cb439794290fe61c243ca876b02a6027c22685c11d0e14642d383e9011e280403d82971d25054e29a87f30ed650a4280985b02ea17f40c480f90716113c2e984e9210e0ed408f93ad27da445c29485a707d201ea081c48b0206054a04fc5dd0a6a15f47da9401013d054e0118535050205b400c807920ea0e2c02999050bba3db402741038916008c29a828102da00642fe9905031241d427481030a6a3a1c73d8fb5236250047b48a5a8207174c03c87f12d1a0e2c2d3808f0772508421e80dd1d82182a06ec6a30d5e18b203dcd2518fa01ec72e40798386492c0a98315029a087c23c801480873fd4a0f826680330a040b685fd02065d6c00c82bb247a040c4b4828102da033439680230a6a1e9439794b50716400c13183410bfa062410f848b008654b4a9e4043a852146c3f9401982060a040b685fd2eb6040c01185dd0a6a0a040b6838b00320a64a1080431576013c10c835f2f263e4c7b68263285e136433e8fbb23564254a6183b126ca5194089950b052a3ccc6598eb31e02360c4048f2880870a040b6838b008605e42de80230a6a0a64a108019020617f49b384e900f203741a0826920ca0eaa06ed1950a6a0e2c9b384e902f216f42da85bb284217f406e827321221444384934d078222bc2d34511a01a40ec0e6810f00d503762de85350bfa0cb43f880dd068e09a41d5cfbb1f9250340e0d15d0b4e3a1206ec0dd28b254d41e090f081bb16f48be90f12076149ca9f40798a6a17f42d18ac722cd013e03c8a010b96013a021c0190206008c2ee83ab00860d2c1af8078813f2b7456b8955157901e6b478abb0c0e24a47c18a01009e4bdcafc8a4a809f5a3c570990d1549010e081828102da013c13994b50756040c14c8175009e09cc245828102da0e2c848814d004614d412485fd157619647e282db04ce098c7dd8731043e196caa9844d002e04d44f58043013e0a8c03c81130e0d027e09a986d056901e609a8515054600fc08a870680870ae407c81650b4e14441f49229246631f468d804300f221d439b89670382037404f8cde8cb30e2c13990910692087caa995a116fe1e5431681cf04ce419481b448b80460f5629a995c809f008c29a828102da0e2c1968053009e0f5410c955087ab008c29a985b2ad65b249d6816100ca233c4f5404f8716014c7b6804e87570a6400c80230a6a0a040b6838b26ce13a41d5834104c609a4032867d2a9a48ac0a690d9228e045caa986cf2f8200b48be82b287570a040b680230a6a040c00c829907aa174c9b384e907165084245827302a60534848900d21b245f4ab48be9022e0eac15a44e98bfa133c2d38fe089170a040b680230a6a0a64081801907aa4d9c196985b20225b2400a94cd00ca233c21a43d5a6ce0e2c2fe85a3009e3f841398153029a425c86c821f022e554c36797c1005a45f415a429982065a1200cc103004614d4140816d0bfa41d42d18ac7031235441ea8018809f0cb414c401981f241d456385fd0b460594124942115763c24991804f0226045426f8cff19720fa404f801900f221fc06e43d5a0ea))) (q (ReplayFast.packedGroup 6 0xfc0f78145010a1ac426a80e72fd20e2c36d809f24ae53143929129044620b20a2c1ef007e1354140816d01ce00642fe8117017e233c0a285a109822f1c42947a787ee3c0a109c79f0f1e20949d2875c828b13540738117017e233cbf4838b0d621b6c3d383170426110c22091d308fe3f7c3ac826311d20d1c1a0814484270c5c35888210a3241ac9bb914308fe16ec109843c8f4f039c36d86b109aa045c05f88cf2fd20e2c04f82631fea10f423f91dc813f0d1c1a0945d110254d48e9809e8db71e3c28c46678bfa44822cbc5fd153e5a9c582857506a222545454213aa7262aa0fcc5b7256d00fe01f923d050205b40f780e705760e2c00c9455019a4ff4a5e974b30b641cca48967116764d9c0bd818f0f3e63dc3d295510682568c15a82f923a61a7cc4686da83df0064140816d071617f49df8188807f0a040b68019007e09cc0f7961902e201e20f7c0190bfa0a040b6838b007e084c0bd93df062e62f47c9967103de07e42cb85a10d7a1e7c3334597899e165c21b8e868b2f039c08b8e87017e02e440e95531bd507be00c9671050205b401f8f93317a17f41c5821302f6165c18b81ee8d3f133c8e98661087907be2fe8e4b1d1e07e474381f303de168463e8de1099e198608797c08b2f28b45128a3f205a28e2109c3170d3d031e41182b280e31eb41898257053500fe0388019007e20a4140816d0bfa0c840c49367064659c40638212878b039c1c592b504c619c41108730828b2e8c15a40c781ce0e2ca9195510c2608849b692b4807f00fc140816d0bfa0064038832103124d9c19185971056031c7c691a101ce495c13383470682423c0048ba30f4d031e41580e706461fe41c5828129ee548c46781450fb255448018347068246dc35b81ab078a031c18988830cc1165e01f828102da17f400c8071064206249b380e7064659c41c585970b42133c4048fdf11c6043ca6294c3085e08843108709090d238e21e91d3086a1eb674787ad18f92026267936701ce0e2c95a826304422024087842f090e3eec3844809a6ce1fde18984348b2f0a040b6936701ce0064191838b2a46233c0a285972aa20d1c1a086b712ce474c40446b7805e2d6a189cc7d2c923a3a01fc28102da17f400c8071064206249b396710716209c14f82a505460a4c848957b007e084e74381f9842627f201fc5fd0312039c59d838b2a4605540a788cf21b21b3c01f8117077a1294743904523ca2c1cb6b4071850205b42fe8071320a07e4154d3670311084e2fe8a9f160a15d41b7917883f30a040b68071320a0064b3885fd1676062410986b70d420c4c2d082a9105e1fdc47181f928ba399a471cfbd25690aa62fe80190d6e168435686a1050205b4073990507161e3c8db826d2842495cbd2871305523e4430e885390a63a1a154c0bf15623a1c25282a88627006435686a1050205b40739671167664141c594f72a4605540a788cf236e43645589257094a1c4c4fa96cd140d0aa682296cd23c9084e038828102da17f4c82818901ce0064b388b3b0716221c4678213106a20b42b987b7062653cc5034213910e59c43cf878f22fa238c0e391b70fee20cc2d0808f038a3ecc10980b905525a02471c21104160454087808f2d79233e073838b2a4605540a798e3115f43648a3488781124a5215fcf8d28b20d1c13b949504d109b613382630ce246da03dce4b20163a3a038c28102da17f403893672abe0622038c0192ce20a040b6838b128e039c038807b02f2548c2da82bf086609b42d4c347068223da15fc28102da251c073838b003201c403d81790b6a548cb3885fd106a20b42d08f8d0b523f7c34088af03b6474c5d182b280f701ec15f985b20e6246a15fc0e7071605540a790d9228e638caa682ad868e0d04ad0407b906a20b42ac8f8d30b6238a038c28102da251c073801902f659c459d87f9071609242fe8773055a206441182bf00e205e4a9185db153e5a9cc14897511b6181cb548a5a80e30ab4038828102da09241c580190ff259c44a3817b01ce0ab440c8823057e17f4443985b146e41cc8f3807b23ae5312443c28102da00640739671071605540a790d9228e638c4439705099e485a443c0e7071645f436788ce857f2cec0b282bf02f2548c2ed894c857f0afc038c06500e10afe07c82bf021e221a156c0190f1e1e7c140816d128e039c1c585fd055a548c4ab8573146e20cc3fb868118c2490470a4957850205b44a380e707160ab40bc85db2a4600640bd967116762536302893310e20c4c4f98b0712724f9a2d4c28102da16a413146279f9251f22d4c34706822532156c0190ee659c459d895700ca400c4198573055a616c80886270b510ab600c967112ae400c41985730ee62cec1568627869625a44948f8310722812156c0192ce20a040b6894712ae01940ed86272af6053c86c838b01ce451cc7186cf200620cc2cb8fdf055925a630486050bc2296a156c28102da039c00c838b2aa2045c1a382ad12cf38cc4fb42ada3a63adc1564957850205b44a380e70716255c140912502d9255e140816d0716251c07380190f3e59c4140816d2aa20d1c4a6d37b0869251e140816d071617f434fd51d031109b6136869f03b600245d1891ba3ce0aca47bd6b328b110ce338966b24aa4684398882f086610b430548e3a0e65b8a443ccb91e8e) (q (ReplayFast.packedGroup 6 0xa040b6803f03de0c5c1c5856501ce010c21987a10d2e0c8c11c87070f5a2c7c51a4707851e1c1a11cc28102da0e2c01f80190f420c5c34b832300a6554438396870f5a40c487b82388e0f0a84b1a97be8d2f174c1e1813530b6563c29844338b3a0ee4267843908765e941e243d58e0e28bc51a857b1cdd0abe30389271ee61e1c32c4123850205b400c803f03de159407387a10716084c83a878902460aec3d282af019a51549fe86972922380481842af850205b4aa883410b525b241ea94cd00ca385421a412387161e8407382130f1241d42b285d30866048c1a3827500a6098c0bc81c50b7a005486c80ac82470e2c3d080e704261e242b2812302664f8415982b10682098c134886f10a5048e07381231c021162091c38b21220ac41578295043e005404181228f13039c13991cd2afa11664578014886710cc92b834706821162219c43310a5084e2e983c3026a2dfc15682130a6213d4bf945658b222d2c4674459a8b223dc7c6945084031e841c585f90b2212e4a2d8201205d084e1e181352a9e56520d1d075007d048ea2588090e6100fe140816d03de048c2138019278e00fc1c581a324ae1c4c394821308b21594b478323326e1edc2ec86a30ffd1596140816d0716006409181a303de495c3948459007e001c07382631fea1c4c2ef842712de4f1c59787ff092a1a8c3c485d9062e15943db8dea8bb3177c2ec85968f1317f435887510b42149c8b346a3ac0e27ea2ecc9271ee65da42538ac08b2f181c4938f732ed2225452c4565850205b41c580190246068c0f792570e52084c0738263200620b224ad54d298a1d5cb7b982488b30d84a17933926a5068e01f828102da07bc09184270aca006419180e7176a084ca2e81a304420e2c1a383410b2e1c3ca1f82b124461acc443821f000e4f1c2fe87ff0f1204e45d1937707ce1edc22c8117094a136c24a85a10a4e5b0222cc0070bfa023c08a85a10a4e11644fc4597abfa2fbc90f4565807e0a040b68019000e07bc09184270bb25a3c2ef896f278e1ffc35182f9062e165c302892712663dcc438839d0ac91e6e110870f29da450c9d299c7236d1d5e30389271ee619643c389ea8d4700fc0f78123050205b41108019000e109c2ec87ff0d460d041a3896f278e039c1c585a9055a568ca9a878f05da09643ab478fad1e001c2ef8019050205b41c582bf106215cc30289271ee619644f589f9094e1e1a351c28102da109c07380190f3e1e3c10986a30e1e4e9434c95548bb30d041a380e707161e6c6ed9353243e1bcc4a34123850205b40f7803f0bb20e2c10c835f285e039cbc983b11f26001cb37949504c619f407c8abb1fea1cc47dd946528f2540cbf28123022632cc76f8f011b8223d479a45d9850205b40f780e707161f6c1319257007e001c00c888100f207140bd88e3000e177c2fe85d9009e17ec15d872d20220584226961291c70e2c131867d06c20d2409187a502f2238c3984881807e177c0f7828102da1f6c92b80e70716098c33e801911020c8491582bb02f21cc402788e38b6a3b04b944881850205b40f787db007e495c4408abb000e177c38988e32d1e181c3a3c92d129628044fc82970e8d238e92b80e707160d849f483492a9a09d43d2800902723eecb71488180320a040b6879f0f361e3c9fe88e28fb70a040b6822106820d1c0f780e7007e001c00c838b0bfa1f6c1918881055a517415881a30e16246c4719073057524fe0e295d509bd246e1a397290b6a1b2c0bc48818646039c03c879f0f1e46dc0e386a11236202495a808f2342168441947db850205b410f8221007e11341a0834703de039c00380190bfa24fc4408317129a17ec15d87db30b641cc312968711824d4c2ec9154929b00640f78881064200fc49f80070bbe0a040b6804f062e039c1c5894d0c423eec95a81db245600245d181792d0e16d44609728929b08841a0834701ce0e2c3859729128f16d43ed8178910300fc49f8341068e0a040b680e70716251c47188810575251e1a083472b4a22045f7493f850205b400c879f0f361e3c8db88e312371f4c91e48e382f6177c02746eb843264c437593cc912b2b04c9f8ae091070e2c131924b057607dc9d682b290a746844164809838e1a8410847878bba181c4998871124e3dcc2b293c3312a2a5236dc98d14ae291c3c38a588d6f411c51846a38bba0064140816d12de4f1c1c587730f3e1e6c3c7968f274a181c1348927125224cc10c82211ee63e0c43895610cb21594c14834f15c2335c83d43979e42370429d8f0084474054884409f9fea385201fc019050205b42fe803f03de039c04f86b306462ed444388cf028a168441a82138f3e1e3c8db93a524ad051619186b309aa023c10893510d46319204fc1ef007e1354140816d01ce5fa400c838b028a027c1118317042653141a383410d6e025c5d186610569088e111809717465a5ca864223817e00bc01686cf0566475c37a878f2fe5027e0a28019007e59c40f784d5050205b407397e912de4f1c1c585fd0d62022c04288cf013e0be418b8213298a144411186db04ce1d647fa86d510122a7cb5389fd072e0dbc58248099a7638d236dc28102da084c1118341068e1ac42fe872911d2096449f81b11bc20ad48398da51d0e28dcc3e853b13f9088e41093770a31027e140816d0032) (ReplayFast.packedGroup 6 0x9dc54795f915f509de95889fc84732d049588b168427011c0f18f8f037507de2e1884683df3e0c57441c5ad9e155422141ab97622e6c5d741a397122dd499a8b8682eb1cbc3f29570828b0dcc54a41358c42188c67841338c161cc2091d55d054a55fa065d4d72f86481c32290f110b502de71d8c6f03e6398a040c5fd00320612027cb5d16aa2d6201fc46708da1d5200cc019009e0a040b6803f0102001c1c5835f043250bc33380e72cde109cbc98263076219f405e80b701964024a0140cb84320e2c13187a101964a640e2945281973e4c1c5835f043250bca4a82630cfa1e84aa6955120120044c558f6b0b7616d414a882f0b3a5a82040c28102da0064027896f0bfa0aa2027c01902460c8c18b803f009e41d4040968f000e0a040b6896f278e1e843fc838b028a039c3ff85dd092a1d5c10f84a5026646540bc85bb0f3604d40658511022e021425394d8826b04d40d596868267087c0738323062e41d43d0838b30b605d406593ed022e13dc099988d0f3616741df412380320a040b6896f053200fc00c804f20ea0204b478007050205b49e387a1071607bc3ff85dd034609cc9ef91cd2afa048c6f5827b02f20f9c3db85bd03ee005410f90b7015a1c4c9d297a1021e17642cb86a52da2181425382018af62aa20fbcb7f055a6442091c1a304e60a040b6957d0032013c01f91cd27be07bc3d0838b0246005410f90b704c61c9417598f282472dfc156826304d20bac09141a38102013c01f801920ea07bc3ff8007050205b49e387a10716080415b86b3034605e42dd85b503ee40e42948f8d0796136c04795d51fea11020fbc5dd2d1e15cc30289271ee619644fc84a720c628120d1c28102da013c1008bb500321acc01f87a1056e020483a81ef0ffe1774b478007278e0e2c80880530346032c131826900ca1c4c392816102660acca4881f70c5a045cade84a50f6e165a100c081009e00fc00c907503de1ffc2ee968f050205b44b793c70f420e2c24a83410b521e3a0a2c00713fa1774b47873b096a1b6c15786b682475a349d24081809e0a040b6803f0ba600643d0838b01020c5c19181ef01ce159426a86970e0e05148ca81790a2216ec27482010a5a048cce5829111da0ee48db95bd103e1d7412c83d533fa1e1a100c82110521d7cb46934e828b0e2c3d08323062e039c2b2869709aa1c1caa8968720624eb4274811702ea0514091846b0a2d048e2e992692e72048c24141459052144c236875e81070cd43af4081809e0a040b68019007e1e8404082b7040207bc07381450982084c8ca845901060714035421381ce2ed435991ef0f420e2c02981a304c601940b084f70266135415981f7022e05d4b0441a38f420d041d582b12b7a4eb449d82108103013c140816d007e174c00c907512de4f1c3d0838b0bfa4484073856509aa084c3c481a302f216ec11c99cb24d20aac1dc945d098209a4a628713274a09dcade942f069602042ef84ad10fe2a5c7d58ab481031edc15f861b010221fa15fce07145e611c9368b9d0af65b745d54239850205b402785fd003200fc89080e707161e8410987890346465428884e902f213542b2859d098208e437a88c1269e2734159945d164a1484a6282979c661eb451742398b7a43c4b78949683470a040b6803f0bfa0064027912107161e8407382130f124f1c2b284d500a655441a085a928ba5b24a9a82b1057e474c5f98511299a647c0328e15145e12b4992412389ea4d3a03cc5c513f1013e091828102da00640f7803f0ffe1774073838b009e0aec55d8079062e0c8caa88341183a5a3c06686070e261d1a03cc03f00321e8411c82b7024607bc003828102da039c02782bb00f24044065838b0f4a068cb4785fb0ffe17742fe8abb0c0e24a447e8a0113f20a5c22e83a706c214bc09993ad27da24fc0b0436181ce01e415d87a10716167426f81170106220c1a0848a8473048c140816d0716006401f87a103de039c02782bb000e1e940d1870d2d1e17ec3ff85dd0bfa2aec57e8607125223f450089f9052e118422e80af074e08e429793452e7204cc1b094bb10d654b412c80ac86c3039c1c5955127da53342d4843f09bd08e62ce84df1ce5068e1b086cb0691013e091828102da00640f7817b007e1ffc2ee80e70f420e2c02783612b3217547608ea10e1640243289257256a517419198d32456563c9a641238032048c0d192ad050205b400c803f03de159407381a30576048c18b87a1303612e4a66838b0646554406682590e5a2bf411c83c5222a0c4c1e0861d145d0f1601f81ef050205b407381a3057600642b28afd0246606c11c83170f4212e4a6680cd2d1a4ff41e089f72d8212ec93591fb23a108e61dc84cf0871068e00c812306460c5c140816d007e07bc2b280e70716010c21981a3078a20a433b86130d7a05e42dd99ca83470a040b68019007e07bc091831707161594073804308661e8434b8323034612e4415851123423e3495a81b100b61eb45178a350af63a1a0d1c28102da006401f81ef02460c5c1c5856501ce010c21987a10d2e068c1918239311a5e8c0bc8267021e04547dd862684730a040b68019007e07bc091831707161594073804308661e8434b83230472129438387ad0f0f12b451747078ba60a3c150963523a640ac298423983de5b2c09180191042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219c54641c5803206740038b2f023a068c0e2828102da07441c28273062e49343ff89270d45074600381d113f9068e0ce800700322e0c30289271ee60a040b687ff13d2534c1bd8dcb109a05043db8deb13e504760ce8007158e006408e806b833a001c00c804f00f201ac3ff89e9237e068c1b68a031f62281a0fbd1b7241507be5828ad283a315d459641c5943215d450d419d833a17f400c828102da06ae4b78186833f18144938f7b06f62e7c9e093812b36150424c91bc833b280c0ce857d13fa013c0ce8587033e15cc4fb84f33396174c70f419f96fa06762fe8019030e013c140816d0356067c2f185fd033a41d400c835929fe0be446a87b7038a1a1c9678a0312ca18120e2d51f20ea4b440c241ab8bfa00640d58186833f00644f4419d833a657208ecb3b03a22e0c30281ef12520dec7c18b9f2782372c9ac8665033e0bec1ab977310721b5c31c8763121612648de811d0a8213c49328ace833b013c140816d33b2067459d8019050205b40e885e30c0a24a47c181ef038a390c59d85e30c0a249c1bd8b0720ba0b0417c964113e507be56f8ae114b2428456541d19f0a287a0e2c28102da013ccec81ab940e0674967801913d2178c30289271ee63decacd9381109a4bf40a087b72ede124c4f9909b1405068e00c8a13153a148c1bd8aa6833b013cb8f807082eb073cccf4145965a60e41bd8144809f00642fe8187050205b44b7804e82d3001c59e8ab8826b29148168a9481c348dc54e4071803246b2027c0190bfa061c038804f2d1e006407080cb12523e0c07289271ef64ac4091828131da05b2091ca89148a4b7c54940e5aaf2285a070c00714362ae45668a4f302e2b42065c5dd000e4faa05cc36d06e62a12038c04f000e4f5a035c079000e2e0c30289271ef63dcc4f487ff0cd64ac44268b18809f0064140816d0bfa01ac2e98187320a02e4360804f0ae64574b458b4b09e60aac3d691e933f9013e2fe80b90a360a040b685fd003202040358187320a02e436098ed06fe41d4027810b021e0454be094c5044201c4cfe87871cf501c608794c300b6188404b87090d9d013e03584f3050205b42fe8019030e641405c86c106fe0d641d285d3009e59542fb872d10b667143d483c1339614c42aa82a1052d013e140816d017201ac04085fd0032061cc8286c131da0dfc1ac83a520ea013c0868071019639ea027c28102da02e4035808109e617f400c8187320a63b41bf8359074a174c02786c120ea174c2528117017e032c3d681b10cae1954b4940cbb08e07da027c4f30d8241d400c828102da013c065800913d61eb40d886570caa0a847f540cb8d82076c31089eb0f5a474ca2b9694809f18244938f7304ce0c4c38996fb308e013c97e888d035502e6140816d010217f400c806b030e63b41bf8359074a641405683b9099e048c0af9195245202e42b9819d08861aec3238645289d02e67438081050205b403590750bfa00640c3837f06b20e9409180ad31da057c8ca9229099e0ee4c8280b9019610f47fa87f6817301ac00c828102da17f40c398ed06fe0d641d2812320ea4b3c5c18605047224a40d18f8315c501ae140816d003217f403598ed030d01ae2fe8019030e17f4ca3828102da6414040837f00d6595467c85f702ea1cb442d99c50fbe02e42b9826b2cea133c1dd80e12cae59ac243810f32d63f7ca8340e1899e10e40e28fdf021e5f04cfe40b9a30a0a040b6837f00d617dc42d87b72caa1cb4ce2808119f22cec0ba8359074a0be4c828019099e0eec05c8fdf298610f43438c1303de178c302892b10da20540708e7a817301ac140816d06fe595439699c50776020426785f710b61edc67c8b3b06b20e9417c9905003202e434396572cd6304c243810f03de178c302892b10da10d440a96f501c312cc5a340b980d60a040b6837f2caa1cb4ce283bb0102133c2fb885b0fbe33e40ba9905038a043cbe099fd086901ae140816d320a020400c806b0ae659e4cb78885124e038409a80b881c32cec7b18a0081730a040b6990504d6133c1bf8359074a41342eb88430dda1e4c14982a3075e0d241eb80b904ae054a05cd67533fa09b4085950680d74614140816d06fe0d6404083a5320a0064267806b0c423eec09a83bb288e02e47ef81db29862e8c21e936f11a65a1a05cc0e104cd01ae140816d0102641400c806b01723f7ca7d869f01ca043c3d689ea81cb0a040b699050102006403580b929f63f7c1bf8359074a133c0b480ad03a20394085825716a25a020e8cfdf099e02b408b9229298a45a427d82210ada15c4384842f21e102e659d84cf01c2099c0e891ab021e0c4c05c41f7896606aa070cb3b019e39ec070829126b107462678267022e3f2440d8e8682d305040fb8e7a80d70a040b6837f06b202041d29905015a006482685d710861bb43c98293054a0a8c1d7834907ae05a49839229045e042486c81d100d508be0569229099e045c0729939002905a6267814102d24d9412b977903ef07dc1178dcb05230dec1b984b3180508be25981a282d31b540b48109021e3874136843c82d305a4085826d33fa28cc2e180b9817206aa0b4c117019e03842f18169045e226c2e1909912962bbc423874b166d038657281a3017312cc73d40ad843e038422580b9015909de07289cc847318144938f7b0472) (ReplayFast.packedGroup 6 0x51606c80d30ffe01e41ae8165038a4d7cb1c86e10289071603c8a032e12249c7b981c4875b2a5493f8a5c829727bc5ec8a7681b346bc069c9e902f617f40c3801901b20eb44f889f5000e27f406985dd069a01e44fc89ed140212f4b909061312a280c1b4814b140d034ebc9871301ce0e2c03c800713f227f450085dd12a612f450296cd01a60aec50343ad81b24cbc4fa834d00f2177c24a991513dd044e4fc89ef140e11d450040d981b24f1c08989f500f227b450385833129044ebc9964b0e2627d403c8a070b065b3206cd32f01b2044c4fa89ef13f227b43718a048227036408989f513de01e41a683ad094a13c41e285c506761bcc86a43ad86d60d34c20411393de16b425381130759129e46e8f73094e49cc56045ad8bbe01e4303893310e227d4089d32d274d036606c81130b5915e6552982f154509e65338a6d305e29aa089d5f100f2044c25282790b2d044e00385df00f2181c4998871022627f42ef80790c0e57c44fa8565926621c41e2980d1406052ea5e89f28227297c2b2980d297a297206cc0d90226129427885490af2171456095e91531044e00386fb06c603642fe814b335a152494291dd022a043408985b50b4263fc121834502f249142ecc61d13ed09e627882790b8a60bc1e28aa48b8b129c55e427984f20cea2d6c0790bbe09142c18606848b249c7b9824513dd15e6253814b800e177c03c8607126621c42d68579153a2b4c0a58ace8af315e450345ad94ce297c53795e914d515962ef85970ac916a65029283140515e603c866f0af10a962ef84611496295c1528a5481a70864ae480d289e3129c2784597894e298a2c1c4a713f115e62ef90de8acb001c5368a6b2506299a2a4c36329361becc4997450f2e31943af961b17f21a64a1143c586d60f122a0c39f25dd14de26a86fd119914b637e948f096a03048f642918f8a0a42291c579121d02062ba808084270074109451b8ba636b2289c385252514362f6970a8a170c943424289ae460a2227bc2a7000113c60038ab889df13542c144e98dea469226fd12b109512ee2f38548897315cc94444b5a5de4b3224cc4b50001125655d8000817b02f49b1448bae3e2502230d68f00011176310961e82db0a040b644599f525cea228c1df23fd0a262cd8798804b0094144443f99ce37ea21ac713251908e65a98b6713de06e44d541918682497a068c68d047102c614282830a19012e7b98f7b098e5d04bae909b2b364e04b8687b90f761c5402580d10292224443188f301620642219d71f0e8a0f1a213d6771cfd0f5636f84bd161104b63bf84ef025a4b8a145c353031a0a2a1d5c5e107550f162ee857d30a90efe16688dc875f53bcb0343ab86de41721b0c40319450a2e17e828a86b3135439588d50f9a4dc21abc37720da0d2e1389624862f09c417f92b285f709a40e791b6859b3dec7b998cc857f15ec0cf42b7895a5c52157cf7b1ee6631cacd42ad966626d2155d5b301990aa633f9108854b129c94142a18e421c5c4e24299a4ba3d94c064297a36e1b4a14ac03728f90a46166925c84ef1f1458a426b92c25bf211cc4b30e2e25e20cec57d033908861b48b7883df3df4bb141d984e642ba0e8c057272d06ae3048605098e4a2a0d1c50f066906761b98143316a16b46e5411dad661afa072cead0a863b1a040c5c32c0e13b42854071ac5639c2035cdc11e6a14f4790404f9b4a3a1c29e8e9a8033013c140816d1f260062011c14329a6373425e8ada803301c4027828102da02041af821912de0dfcaaf801925024f7495580070ffe1fc4011968d22960a6cc2197f28033013c040828102da0394967801900d603840038abb0bbe181c4938f7b280a27f2035c04f050205b44b780190bfa01ac003815f0fe21ffc33586e11b8d0396aaf837f06be086438040e1871a51cc1af984506be086406080ad26c6090ccf38277002901ae1af821906fe557c0c280c1331d013e0ce8019050205b42fe811d20ea013c0d580e0809f0674027811d00d641d4b47828102da177c39580190c0a048c4938929126609cca8f8f7b1f0621c407281a303a2601cc148f61264e0be43b98141019e5cccae895732d3a4654a2e82ad03b10746a408a98834741d4552976314ad03863ff80070bbe59cc2be8abd32122b72035ca07009e067408e806b20ea03843ff81a30af615cc00c89e9062e09cc140816d070a5a3c0038b83249a4fe44b58607140a172c41d8c170d62375c3db90c7109a14dc4c188d708a227e20d1c19d023a01ac83a968f0346281a070c11d00d641d4140816d12de0674003801903de15cc0e8857b044242f40b480e11f7e08e452c8a950e3e4b7a11cc04f0d62129c606422181ca288ca748a1083a3001c50d8ab915a62b440e88a9c83df067408e806b20ea5a3c00380191706068c3028a2315a65d1c54a406b80d619bc0ce87fe80d706740038019170601acb478605124e24a47b98f8301ca280c3ff81c5ae1a281a08ec04f033a001c00c828102da17f4597811d0bbe0714aee91eb02465a9c0f78575156e642452641ef800e177c55c9909149d048e2ef8605124e24a47bd8f8301ca048c958800715722b44a8d8a4e838b0674003995c823b06740278b2f000e0064140816d023a25bc0e28a23154e2b4c0f78acb06da42e46e58ae10286376c54a41d1949e)) (q (ReplayFast.packedGroup 6 0x223c53e41b5934a60bc4d140d7836a05ec12781b5278e00cca5e80cd0e2648f43db82e701ae261a0dac24f2632117400c83830bfa468c06980d91ee213541ac81c508c206d40d687cd29925df4389821713de08e4b9f8bbc842f085c533424f803217f4127971f0196001c03c84990bbe0ddc2fd923d019a613c3db85a3158e3c84300874f12563f5cb98886d05f21dcc4098a0286ef0064127971f0196468a127c24f02f6093c9e3803305a34b3c4c38a0524e2280a157c2af1409093e12799d9234603644fe423981b20e0c5b5906f05a208e2127d1a301b2093c50d80d308ea41bc1689961096a0f12127d1a301a611d406c837720de093a1bbcb0b167e2bac1bb80db10824d62270d34f099a1222059c9eb13f202ccbb2418586364d7c529818486e313341b844bd8cd62c4a253c9d713c90eb637493d329f263ca1b8c6b10b3a0ee4c92978085fb596cb2f42518f6e0a045348a39151e06e60dc82fd11960dc445e821504a2033cb2f433b8e5a56ccabb882e81af27cc4f789eb05fa06e406b928685cf4f1ca5e900706761a942fd9069019a1c8c91e8679064a5874a99821105ce0eb488f8833106a195488a42fd85fa5882168d2f9000e0b4426a83018d520c0210bca35149e085c0c68dc903724bac5b9449d8e3227ba163ca39058e287224ac33f2df10b1e17e82c688eb0d6c26a85412502030437e948f27660874a3e875f074a624429b416f940e27a44f9816f13dd06d619286b318ca1d747ed867d036911869a783ac878b28445048a0d078a4cbc505818d14110b1e1bb82c6836b54cc7ed961d036a00240ee424f849e27c21e2c1b91b910eb695c875a86c757642a44357b1ee48f2155c7270eb906a6536973f14ad05162d8849c81cf08047c585dd028a0d2c1ab83af305e036450080e70576034c056838f06aa171c4fd8a03096657e47b182ab1fee27b449986d501823ff44388241301a27cc3eb9553237206a49fe4357828a0d5c1aa85c70bba4dcc4f7435781b228021a5cf8b028a171c06c934885d3171c9a44145828a281413cc5fb01b214d406985d704f21b64af39407019a18ac3768449268e13fc09282bb02120434244427981a663544fa80d904f10afe184839c84f3280450184b32e41052e060870506c63ea20a2c17b01b205145528ad915c24b3cc864145940e27d414c834d01b205140738a0113e640b4ae489ec828b1774091ca011ece27ba06cc01913e20364069971f09aa048c0a5817b0e560d6446a875b0dd21bd49fd814504f20abec178a0284f328840ce8adc8297036409180d3003214d42fe814b305e280c0e2817b1ee2093e4f489ef13da0d5c4f9414b81b2048c069971f003214d42fe8a6d0296071452b817b14423dc4836837706962a4a0a5c0d301b25c7c9678add2e12249c7bd906d0295048e503827906aa034c26a80d92e3e048c12742a589820f4c736427981b2034c12ad71f1409052e0bd8a208247052c157896b0245093e4f4817b01b1080600c89f081b3006406c89f0838b135437e8c6525dd067ea5f852c82d3093c509414b8b8e17740cf411393d22814c188a0281b317f40c380d9278e044a0a2ca91305e2a4a089c0d301b2044c80795f113ea034c80792cf003213542ee8a0706de0a644f991ef060e0e6482e814511bd036606984d501b2377c06980d909be57c429a82790af2034c26f92cf0aca4ef206cc9f50032044c0a580d901a613541a689ef06d64b3c2ee89ed265a237c0a2905e81b3034c26a85350bfa1be42eb972301b2026c41f875f18ca16842939247104a361cbab8eba8297006406984d50a6a4bbc8b886b3259e57c48e387130296297c5538379173e15ecb5589b7152d052e4f7836b140e4b3c06984d5173e60744be81459f06048e06993b91409044e4fa8a072bd2280a06cc6f920d5034e3ff89f901b2006406580d30bc6044c5408a7d09ba2552089c0d901a6178c0b480cb1409036600c80230196118406c80d302ca001c2fe811305d21cac0a28a77157e60bc55e8f712f0a080409141458046036408982e90032032c06984e11ef64ac40a5814513e1052e01181130e5603641748019019611840698165000e17f47b89785024615ec5434145854a559c50241138032034c0a589f90046036400c80cb08c2034c0b280070bfa044c7b88bd90b2e476c52e411397b209e2011c7ff0032032c23080d901a6178c0a2811306fe071453b8a8314fa008c1bd8fb127b229c453f8927063609520e2c1450196034c4fc85e3140a05a64a98a008227044c0a2c0d9028a032c0698a07038a05a415f84e113f10afe1bf846102ca558c157834126be048a0b4d4d32c8e27ca0a2c01901961184069814515060dec7d8816914fd051606580d3028a281c0b4c0d90032032c23080d30bc60eb40b48abf06fa4d7c18d84dd067e0afc9268aa912d62d921d6c0d90196034c1d6837d2c8e4d7c18d833f249a25ac50292df13d90eb606994d307590516230800704f20ddc0a28fb114050516570982f15bd032e00389fd0196036403c83c506ba034c2f1935f092a11d430340cb800e27f40a28079078a034c0658475924e3dec8284145800e27f41e280d9028a01e4065892b10da0d743be8fd7140628044f582f90afa1a3440b88150ee61edc85f8b28878b03641ae8145132e034c4f78bd913f1) (q (ReplayFast.packedGroup 6 0x4c062842713d9062e2f08a050b8e062a059c0790166032c50285c70bc206d43024185895241ea059d685016606ac1aa80cb2ee6591c2f086d5130e008c2fe89ed016a49d44fc8a01030a41ac4fe82a513ed06ae05985c7019617840c5c60512523e0c7e68a028167281403cc04b019602ccb4296390baa261c0c58393037227cc501807924b25c7c4c197951401062eb1c89872a2a5cf413b9797124e3dcc92e97690e2e2a3a059d68506ba012c2ea8023130e062cb8f848b019227b43be92e50165062e02596852c72261c06585e10baa280c50084c70c12249c7b988ff20f227f427991a30bf254642e080cf088a1c5c25040b1833a27d2025c04b019627ec3018a048097032c02580b1069a12a483d88e531c2261a058c0cb0bc2062c02580b10b8666ec4c38b112e3e0dd494592e1035502c60c580cb009602c4a8a85d70373178430289291186008c4f989f513da4cd41ae8a032bc6210c4f58773051502c6058829913e502c62f080b1036b249c096cf7324ba27ca058d607163a26c4b8f81aa80974b1c05880cb0316261cb42971f2a2a27ec4f689fd1402012cb1d8a0280971784302892b10da24a448688b7124e3dcc011877f025a012cc9d89e924ce27aa0cec36f069a008ca7983ab173e1edc17c83070e264c4a058d685258e062c8b8971f0196261cb1d89fb0bc21814495886d125222dc4938f730a6a280450181d513da131c7d889250efe204c4078353066e1cf405882288317062c00389fd140a0ebc4fd418b965e032c2f08605126621c40c5836f069a0e6a0c5c0cb165e178430289271ee61ffc92e89f3165e032c2f086050ffe062c4938f73000e17f40ce89f506ba4d7c3be85a313d649446ff818d13d906760118385043208b42458fef2bb25cbc5918035086a24920c5cb2f0196178430289271ee649744f980cb031658ec00385fd0b4613dcbaa418b965e17843028929124e23fc7b989ad1642302429f8b1a82f703544e84123a53641aa089c8c32afe0a34aae40e381ea288206fc0f51415008e01189ee81af17841b7969e806722d40df4023819616bc01180d702f6261a011c0cb0b5e032c4fa8023024600cc4c380df295627b206fc05f0b8e17841228607094a0ba406086fd2076112429b40338246171c06585e100be035c01989f5048a181c25293cf0ae60ba401182810136261c08984ef01821bf497786b5011e57bc7d981710eb2110407180df11d25f64983833f08b1048e06b8033019627d401185e103160d3450281232e461c847d38a02831727d4011898701ae00cc1a680cb06f2178402f8a05024627ec26a85c30e4252ac5cf89ed190a0d8c501402380be008c4c34113a4e652ac4be94cf1499035e06b89e881c30b34b3f40d793de3dd4065ca0700bf006402f89f081032b9c58589591601017e06580d701ce017cba589fc80bf280c04080cb00be035c07080d304f20afc47288db022615cc4fe85fb09e640bc3d1844908964aec24b93ff225a5ce433d90668227034c26f81b50c11017e065808100be035c06984df140227d4184839d11ca236c6429260821b0db411040e180be27d2040c05f259e27d41578a03140a02044fe877b061248f43f493f513e5035e02f96848197017c8d64081822627d202fc0d700be032c069817b033a0d6c060821901c245c412186d50102062c5078a8114fa178c26e97f081030304040821906b6090c378823d33ce03841c19137222a216c94f8c1f0b6a16f40048485021a55320c5c05f0196034c0ce80c101020d6c1c18219069209bc11e818b04861b548b892cf140628144f982ff06aa1dec4624081870602043979026833b08040dc80cb01a6175c594877306ba413436a97dd0bee017c7eb82f90db205ec11c8a0313d227b44fe8841033a12cc30489f312521df445b88c325d227aa0dcc0d7037208e42598239259e177c30389291f0628141aa883b0dba27b20dcc01914862a04afc8a7c836b12cc50040cb8402035c2fe91a30bf6032cbee984f054e139400381b5245a43b20dac5fd2639032e8d185fb0502017c1c182d1297a5f842379069019a4ff40c780cb06b6086489b965f286e116c0b6c31313d5032e2ef898704722814c3889ec810308641ad99e51fa5017e06b805f010200cc4f780cb01a605b48b88a43038a283a065d3bb0103020402f81b50bf6613cc6a8b2f01965e3438980d7263248b44fc8a0113fa27ec4f685dd0aea0f52040c05f036a17ecc2798d5165e032cbc6871301ae001c27b89f91402280c4fe89fb158e1774276877f0102114cb9341b5a346017c06b80d322e228044f489ef111e27b202fc24f02f6085c02f824f00660a042fd835b01ae0e0c12881b5037252f423790690bf6410a0dcc4c7259e27f42ee85a9006506d61278033050217ec10b835b0706263c4d284dd036a52f489b846f019a264c4c587b70e2606e20dac05f036a27f2128c21700be27f41278033050217ec1ad80d707062b6426e982f15ae52f489b846f019a1c4c128424f93de0b1c127816d042e0e0c1ac91372c8e53243c18a09282a28421acd2cf06b21e0c507435986b21e0c50f4359a6120b9e9908974858f093c0b6821706b6035c53e8a1d05ce2b5c98c960526be2b341638a8e85cf64f4984424fa59e035c56c8a6d2f9e288211cc0d71401085e06b849c838b) (ReplayFast.packedGroup 6 0xa1a24bc703092d12863668488893b12341fa8cb489335e3cc354497877622e2246c4750916102c1f98c9e8917103c20687a688eb32ac936841107f63be2237c42322fd1176ccf991688b30ad4139832c88a70cb462b832e886b26bc4b98a72884f369c75543d5885a1b0217accf305e90de61bc932523065dc21e2cdbd1b720fac6d943af905e0c4441a43ab8e2e2f921bcd32506f2100c1f58c9e86f332441fb8ecc86ef3d547a687431e610dd631096b4843b17cc1a28219043a669491d436d87be49dc33d979086c717cc00083078b9e0c1a17fc2ff25410d662e897d086a7481415d914900ce45ac9ff434b9d265974747433789a6000218bd057226a5f52183c4d30c2d0bfe48984ba83b30c540ec42e98eda43ca11ad30b0dda37bc326835d046a1654c78966482471884aab40cb8246032a173c06d0c2a44fcb7942d19c4a364c2a18e368267402409942cd95fe1b7459a42c996062d2459840ef80c203ba163d71f00010b0e1ad948a85830cb472542bf8dea000215bc6490c9e1d7a157c48700010a9e95d872301990a960608487243a2e8214cc0c10dfa1354243428d8862422213cc40304f106662838199203e09c2145c1fb076904c6283813082eb0e143f58174800f001c5ed4279800e2eb213bc00714a109c6003858884df001c2644251800e2ff2127c007170909160038b268487001c5a24239800e2bc2116c007133d08a60038bdc8443504c1ec8438842f019c02c843c84031104100843c842b35d46bf83ef1af108062cc922283ab42b4bed41458bca21444bf898112223f740a28544838b4d1c39841bfa74a06e68db82688003001c000419d833a06aa0dac007325200020d5c38d24750676ca493108317192c9ba4185867a47520a5c6fd2bdd04b637c95eb21e26324a3e412382462da43bc8b6e82471dec5c04113822627644018ebd100a3d3a089c7731262200c79d880b1d7d039e239922481c349ec25c80e10b16100c77040e1881e5b1a06cc0ff1a21035e6358e39080638f2069c0d3174e1dec5ca40d38ef21dfc5cc40d18e9a529a065cb6d171502d63e8984c8167035418b40b1800e27fa02fc5e70a45012e4e984a680331e14003c019000d008e9a7862d0d4a1d62003c9f1009602c400380b5140a0d542e380d30ae6008c02f8a070bc202cc50080d913fa032c41c91110ee627ecaae85d309e627dca94926926d212b401d8607119e249c4f48f7b1ee6560ca42884c8197017c50385e1004625ac4ba897711b621c430382cd2e2627a44fa976d030902ce02f8a070bc20d542e380d30ae6008c06580d113ee130c6918ff713da1b54059990d13e903461aa85c701a6133c17397fa8197171c4fd82e7222102d650280d30cde4a5c06585e106aa171c0118a0301ce3f34bb6896b12ea03844f44007800e032c2f080d10162012c5028355130e02d4a8a89fd01ae044c2e385e10ae627dc2c084c513f6181cae585d309e624a44f48f830bf220e4817877308924da4cdb411386aa171cc3989291f06048a06bc9ed30e2280205ac3550af627dc05a8a01099a4b049dc40b58b8e1784c3884c701ae27b430389f5124e591c096400781960344058804b0ae6001c4fe857b000e27f42f08987140a27e44fb80b5097e51044a989ed124e28047b986b124ba30344f9964713e9034616880b1804602c41bf835d01a2034c0a581132efe49444f58137ac7e27b2089c04b01a22df40698023029627b41a980b106ba21a4065971f0bae28040738a032e26574c38b92e513d622ec8418fca81a3008c058835d01a2578cb1c804b1bb21ffc82695150daa27ac97689ec81a3012c068866f2a2a1ffc4f6835301cf19bc94b80cb16fa27cc501827124b20bfc2c3897d022627da068c0d101620d74025857316fa17543ff8869252e13cc8d181570bf2170487584490fd62faa068c66f009502c6065968513ea02c401180d3201e052c06840b181965a1402585fd030e039c05840d193da40b450040b1816227d401180d3029627b44fe8a030b0e27dc8169341140102c601180d302962df48078a0100f31bbc4fa404b8162012cb89804b00f202c406580d10bc2062c1ba8a05026e27d20c5c5e1162e2c3c1b781378952528a068c0d30046052c2f0805f13e65c4c4f489ed13ea0d2c1a9848d09523eac4fe88eb14061c5c09b85c3201e2b12058c079019602c41bd85e3004627cc9678a050c0a2e7c9ac8355124e0b0438980cf058627d410a925e8163012c065807901a6175c011814b13e627b41a980b113ea06e41bf85c3059227ecb1c8a028163534c4fe802301a6052c4f683530bc60b0409b90d713f501e602580b100f25c4a059c0c11fa501e601180b100f2032c2f080b3019601e40c540b38636590449392cf0c0902c603c80cb259e02c203cc0230096034c065807913f602cc4fe976d13d204dc4fa96392e3e574c5018a0101a227aa09bc0d30046052c4f6902d1402403c9a08a03056e27da059c02301a6052c4f685d701ce27a405989f506ba574c972963f13d502ce06c8a010046034c0a586ee80f3032c2f0804b01a6008c2e190d7033a24ac4fa886d2e3e58ec5008a030efe64ec4f595d32e25012e06585e1009601e450285c706aa5dcc30286d512523e0c41c8773016654544fe87ff09e6174c0c585912a5249a485a803b026e)))) (q (q (ReplayFast.packedGroup 6 0x85611c8215192a0fdc76d42399dfa0d84767421587d60fc4657405187160fa400c80eb01621344029808302fe0ca419686eb03be113c293824904721ca412f825b0536083498d8093226600c410a84871bda4d3ca178171053e0f1402884ad04860fac1f78f2484873b6c1fa8eea80a34e1445088a90e6e40847ea8e2300a206f491f86631d9908e605884d10eb9035e05885f527a1020e72580b1300605fc0ac912b14062814503833113e9014e91c8fd10eb9006606b83e900a605fc9e389fd098200643f883e90b4e359c121405381ae0fa4293838b00a602c40ac941b037e1bac254405381ae0fa4260852713fa0e2c11c822d300617d426887f1009605e4029985b0a9e0584049812505ce122c19683291cf2020c13183410569020e30980830965153e06b838b0a4e08e411685f502f2014c4fe980300961fc426883e90982016403282e704c60cb41948341091639e415ac54f081a0ad22a7c49119490ad61f483f7081e100c7878f071da2080c89e90fd0569122e69f8d4907ee30da11cc0d707d21304293838b0472122c19486eb016212a62fa84d102f24044c2d80c52102333a245c0d707d21304293838b08ea17d4268817922b216a223ac527031108e61f48099065a16a4268823918d50dd68cd824085cf035c1f48527071608b4c0185f509a21fc402581791d62321c92283f71d5506fe62781bf1a3e2a8a0dfc30d060a2a1206bc52701ae261a0d0c4a9190231fc1fb8e9c81af0e2c2fc9523028202c426885cf02fe600c1ba80d7176a05541f49113029e149c2a781590342333c23a86a9037e13e42e0911708960054aa795e505ce44b20d0c38b2a460504058817f0a4e05541f4911306ea13442a7815901ae5e7404991df034200c48eb82632f4a122a2a7c3e90b52477c71e8ce101fa13c21bac375023a0ca21bac2f901ae0e2ca91815507d2444c29386eb063e02c4c0184d122560dd44ca89a3134e264c4e1958688eb134423a83790a9e020a1bac38b2a4605541f4852706ea16b404943758716149c05885cf2a46333c1ba80c50896087c1318553015916b60158031040e122e245976b01fa338c1f58ce48917122c6988d3907de350a1bacccf006e12d4b7980ff0806344a06bc0d7065a04760bf80b081af035c26880b081af0e2ca91955104320d041a383e90a4e02640a781550a22444c058817f023a056406b8986823b52342d68379023a608c1ba45ada3a65bfa2d4ce3d18d60fdc71d40d7999e00dc06b4441888211d44fb45a3866a41f22d0d34f0001167615b83cc8b2f019c474459189223ab221ec5c1015205e21bcc43d06f227da2c7c50f27c9162e0ab951931666314b21458986361f74ae288328b0f1bf4af6458387864d0a2c0c5831ea216047af45838b061fec4038f468b073d4c3fe8f3c8b0320047a2457d889e00022bdc59b0f420eba297c59b0a5d0a561e383cd052a4f422bcc5b71c0915262f89302825b02c42a48001025a1be42bd8754842b15e410a457b8d321a9409695eb291a1e2c1a093b6825b04b40584575a45e504a096c565025a0a262b1875e825b15d42e886b10ac60a2430b812d000115d62ba874d104646722bcc5791af60fac6bb457987ea15e21e2c3c51b7a36c41f78db68af310046b945758ac61d7c2b2c6f90001158e058854989a20002148c17903050a2e8ce80b083f745c400040ad8c2602b414584410522158c2bc81fa8747141c01241fb85b6184c056828b08820a442ae8563088601940fd81dd00020ef488b83a3029e4d0ca2d914687470b6c03281db03ba40040ad83a3207e333c11643a39f66095c0c383a32d4a0d22145c0ad0c2615244fb4245879625c41e441fb815a0a4430982db00ca5634341868108ea07ec2fc85670b6e17e430b824483f7056c09285670be20912056c29105b607ec05696e9048f17c405840ad85b601940fd812502b6159416d8065024a056c14884f303f648ac3109411048e184cced97cb26860a2c05683ce8acb149c04c4549a00a11d2148cff50a92184c2b284410aea0b6c0db814105f22a1c55a829113f915d63098565088215241228575273515e630b85758b9e00022b2c2db03f653340af85271829152630982db07d211d40fd988c8a8b024404c805d087107960f290ab044e22944a186e48a833e4432990e90a2a11241e5453f98de100c72f453789aa0002293c17d016106fe1c58bb5037d136e26d85b284470d6cae391a90c8a088a291c5f90b1e3744aae9629316513de03188e889e334440b88d94815702ac1a442fd85fa0d2224ec82d0ab220d2246ce3b0a76365216ac2d522e5088ea7d97868087088c021448b891634cc1f58d3c891710041fa8d2e88eb11d4246848b093a3272272cc211832300226fcf59098f3a5439f8e7881a7034c2638bb2878b0f1420083f51b5d0c2e346830b1021133e1318ddd04cd13262e880b0898f20dc0698ba50f022e5a262c1810161130ecb9937702b9096612c914c897f0e145e944bb8cd2454a25cccc70e7a3322173c2e7096b5bcc8b28c9886ef0ddc4ef873f0e823d22259c4b3096a3c9c1f58eec896b0fd41f78edc89673bfc76884011e1d12b67868efd08023b3a254ce9f1d4a0fc464141e983be07a211cc0750471129e37f98a4850f2b6c5348f75143904ae62d877302560acc62a8c530a0e) (q (ReplayFast.packedGroup 6 0x12ec74845fb80ba44a22fcc5f1205d17de2bc930c899b13340004547a2020b1447c442780120f321aac7c109c9059e2f6857709da050c061854702cd0ce66d483391d4e150c75c43398a76109a143c8490e2e0a1a0cfc3390bee0d540c089f500023dd44f7819f1ed2280219cc5f913e20004060833916ae52fc05ec27306be086405e91ed070a58d411e45f793e617dc2fcc18113e917dea6989fd0be217bc000925b301a17dc46e93d11ee64b2450043398bde0d4400080c1067227cca6989fd140627c4c3b859514023d9c4f782191f3224e444288dd300d0ce62f783388bef07ec502800109a617dc501859f054a1b544fd85c91f121e044b58977306621c44f990332f7227bc2938a0717fe27a22fbc59b1405174e7d094c489af135c2e945f58a8a03822f3ccf32dda45ba2f0d1d3232e4e347f3443d887a03c2158d68d0bc20ac22f1c8351066171c3ae45e1ada6450a2efc5870dfa182c34c98128bbb50c42cf905532561b1c2e397808baf030c2588d388bab030c6a045d38b264b6a1f2c67b07c905162bf81448ba3132c8384145818612bc0a245c78eca456a0a2c37b0f7a1c5c0a245c5a96221722e1c6c50c3d16de01883c90b6b173470445b39dd60ffc79c45b199d2203466a45af9ca6398c1f68e7c87d339441fc8e4c84df0fa413743b387d20eca203c40713ed16b634789f6881310244fb4405880a27da03ac07513ed01ce03989f6896312c44fb44af895e27da2c2c58513ed100e20189f6880310044fb440d881a27da2bfc57f13ed15de2bb89f687fb0ff44fb43fb87f627da1fcc3f913ed0fde1fb89f687eb0fd44fb43f387e627da1f8c3f113ed0fbe1f789f687db0fb44fb43eb87d627da208c41113ed103e20789f68817102c4fb45a98d1227da2d3c68b13ed08e611c8e408ad30d3c49a455f8e42308a1b6c33706d909e600f827885ff0dbc17f4499a61e126225dc04d09750d4e20e8352831719dc0c545258abe1492146c64905190d661ac80b0872b0e5405845678c3202c221ac9af086a28b22a7d17f2e2e038229fc64924dd01f6008913a807300e403e90248a733464b318d08866f02c42fb85950a72185cba59319066e060a29cc0b125ba16542fb87d50b6e278c2b3806722d606d60da80b087ff0ffc4fb452387220cc409c4511a1d613cccfd44f1908a61fc41f44c18f9e662225ac2251fd912ce742853b0a72368a256cd991d0a14f473544ab84320d6c1bf834885430a844d044a98da21702251c7170bd6287c4d1837b01aa12dc8598fc709562b72245c4a313ed1206a1a832882a32f9c3f190772652112c0a844758b9e02c2209c657007a401420980b1214a4e3c221c68300d238ba06cce3d01b231aa150c2a10e3627221e9c1a7138e26f21e2d33307c50d86341867706f106860d089f68663004c00880f681c3038422189f6847308e471e42e7a9e206fa15acc7903c6386211cc7411c890856811921d0327118c81740eb8c9e422a061c3d313ed012e025899c80a7531ca93817880330064028c5f501610066061811d00a611fc23684810dfa1bd4374801913ee13348a290870a4e0e2cb76805107ce05e40679213263650ec1bc86b503b60cb40df80ea8187014c2368481003227dc2fc80c2831358b49a740c3ac5a1462029c053018600644fb84cd071602c42fa818902f213dcbfc87548313149c1c5805100ce25144748ffc8187014c00c89f733b2030c26686b5023a0f5c1ec852708ea173c2c98ec503125444241844b002a03149a197d92fd2148cb5c87ee831300644fb85930b9e13340c9844308d6156a061c01913ee014c1ec84cd0a4e539c06181890162064e2fc85cf0b265f647628443315611ac2ae85c0831300644fb8053084204742fc852727a20622061c05333b217e49d48083a7a202c2029c0530106030c00c89f7099a149c1c580b1300617d40bf87f1065a06fcb7694e500a205e40679213216250ec5a8869b03b603ae2788e491b1638ec6b08e0b21a231aa061c21929661fc4058821901d6030c9e497e9003227dc2fa98ab300a1464388937681d7149c1c589452aa1020e029801913ee020c26680eb077a035c21d40eb8a4e0e2c075894502aa053c28840eb93ee17e4c5584fb0ad2035e2c980b0810717e4293838b0056467c083817880a70064ae789f680a34044c2d80c48033149c1c583e9003203ac04180b13006173c268817f065a0ca437580d700a20f843f885a52d1a014c9a7928f23be42c401b83790c16538a029c7290d3a4d2a028c0d70162020c268817f07160ca4895832d0dd617d4c01801901d60fa4293858d00a60144101869d042a549412181931cbe3754258898c832702c42fa808309a205fc1c5832d00a21a74354801930060ca489580d70b1a0fa40758053042a090c1e680170a4e1baca92820303fa0a040ef8249047237ec21f819311421cdc91f8e1084875fbc9a74239810602c4268817f065a014435483e901ae163400c98030bea0ca489580eb00a6085487e8527040607f486681df04720fdc1248c69247e22b480e8c4118ba4e146654215865a1aa410181fd0a4e4334194828103be092411c821504860b9c15a83f709690ad66468dfb117e388432082b485cf18fc1f583f11bf6318c01482b59f1e48fa121c527219a14fc7694239aa8a1eac3b389450ae1) (ReplayFast.packedGroup 6 0x40a1824d0b9e18342cf85990b26060cbcd837f06b6086400084ab01b653548a594eb08da08f206dc1832f3607d47de800102da036c13f416d83065e6c1bf835b0efa2d3c22d822302d9050e0a180cf049a0864503903f11c2060c1ad837f2f360d240fa87131f7a097c7bb96691412495418941439a4a00041268a0722e2050c143836d2f36429c2858a0924aa16b4747436d86da038a143c287140d0db6ac28642850f03d44c3424d940e0a1c39a80f32486355211fc37f06b625441d841f586fe08641ad90a72f0e55b4b2c8fa9047a0a6c0fa40e381c626920a1ca1d01aa2682097ca070be600042e7812f2f1e058c3898183028608fcc018b8d0326536c079924305ba161c15b80992d06120c9d584451316289c50484b10a1908fe50385f3025e41bc0a1818306b65e3c1c4917b043a0e948df877d047e492460f809906f1050e0008a07025e060c1ad81630712134410e82d9074904be0c18a0707060d6c1d28a07025e00042f98039049a0c7c04c986b06da050c0799243275666c44c54143afaa173c2f981430c2d0db650390572faa19e41ad83830002134420d821d0535093650390572faa0d6c1c1812f0be600042e78039049a134418b821d2716580ccc0424d80720cac17c8a072faa1edc1ad9057070617cc00085cf0c2e0db4a3280f32486111c861858729c61f7c4fe85d704990db650397d50002173c2f986170072050e1c196830b0e111a097ca07000200e41c681ab0432060cbcd835b1fa608fc25598af2c9e036e195903f0a1500e650380010c7202c42e799290be6036c988819d0356063c097870302860b2c2cd95b320960f043ce81830a5e0c941908038859700042e780db025e067438199290be6050c165836d0306185489b896f1fa6026404d84730b5d0b2e0d5939b03062084bcd414389a66024152412f800204bc26981830002036c0d5819d031e64a41b681430b360f041f4424d9312264c165899082870cdc00089fd3252050c2bb89fa82870e4c19b89fd01b606ac3db97b9021904be06d81ab0f6e0004c0186d90be65ee42e78337273660242b9812f01720e4c4fe810d93e624841b98143254e27ea05cc0b9153a2a145099753153502e605c810c825f2a3c50e8acd2ea62b12086ca93144204345688c0b159102e64f480b9025e293c4688a44825f450437089fc81b713bc00085cf0baa134c9cd85730be660240c083372f7264a44f4812f01b62972097c5ed030241b444c891101b629145468a8b2e7e030c276904e81b704bc06d8659049a2a740b38a9a825f299c53280c3025d19665278167149919562078c6e89df17542f9800109a6602419b97b902be64a427780c1054a1bc438191152f2248ec19e8345047a48741b69107220a19f41bc810b13d2195468789f28cab036c4f745d580020cdc4fe99290ba91186bea87d30be641a42304641994e3c04788861508223c2231cca0701620cdc00089fd019a64a48bd80c31cd9189e73683fb1d0d1186268846085fb0d9417e461f80aa39d230ec4b101863c0230dc59f27a1181e2578e7a8c0b169c79446019486291cb188a588b5f16bc3008c7307e23942300c3fb07da31b22d7ce611ac639346908c6e87d316bc1f483ef080a39822eac36d248603cc2ea45fd9426282c8168a228bd30cf48924567826e04b41ae817f125e0604af18735248603cc2b380551aa9159e0968a00826f27ac00095df0ace45c40d7813713e114a624784911a5514166d2853b1cd90dd61ba848689cb673440f910908811356a5a8182852b0a54b9b44778ee218b2233cc9907da329a214ccc10757101464c4355997233041fc8ca684ef0eac5f0424f99460fac657422991b20d620c9c9c10e465e3a097c4ed0bd103ee27283550f7a300a00ec6012e2e14d430086070bfa19d426a8de107c6483c00480fb2d6200746368c430052064c61d8505023609c448c888b025d064e33a8ba307c5007633a83e300125ac4802920f0a6a48142038e551a26383400e81e30326188c1148ce32156228c74142298cea0f8c00782290ab611dc000422988ce11320c9c81f1c1a344c7e0875104ce395c1258a6a803b007472a8d971c1a396c31e81e3058a19b488088ad1162407448f8197236a1f241408e590ec2191c41287b081f7180433a83e3008240149078607240a17f426a84f318fa101c0c9964313c6227c07d84291b2e344c7068e5b0a520b14412822881f7227c28085350482093c13b8de1003a089c6858e171eb2367c07d81e304a301dc4f09100849f336466e8ced0c0a33520c9c6010c0e19d45e181930002207c2799269205e438432387650892538c7e0419383263c12114c24f04a2036c25f82288c0b09c488088b5123917f630086750bfa5c5c30c91190c09186630c840d07fe31b230ccc71080e393a302c6192192181230cd8230af217c419a8ffe8bfb31f4203800108e2397226ac5fd09aa081c30046098c1231c41fd8e5e8c130fcc2068c6e8c0f31f42068e7a8c0b333c08b822c89ab180404c87f90d82000426a8e6d07e639ea301cd1714cd180663e83fb1cd917f63fc86750bfa443c8b98c7d080e39722fec2070bfa31f225dc66909761b1445688b50eea473a2fec1fd03be101c20687f91bc2397473d8e1b221610a490290c10ea633bc6928e8310ee21d480e87372156))) (q (ReplayFast.packedGroup 6 0x101c76941a781f2139c0cac6150223648cc9083f11e11005e08286a90d5e03e42738615036e05fc6f98647000e192c32486ad0c4618848b981fd0222005c89894072f1e21740d38b5f2db20c241819637179d005e3578649000e185435681fd009a06dc32586450c8e18bc0ef8249071a098ca2e80170305044671c8e3b07da38fa00bcde1282e551c08890e5002e06544508737247e06ecc4e8e3a832b06540cb8d5d050655ba0fecd191a260fb468a41058d521abc07c81b71be6001c230864b0d0e033c9d8885d0e26082403681051112253c3a48a0082ff001c32586a90d5e415c8989501041217a40bf88e0830f19b42a3412f8002134c4c44033858a00ca06fc0df1daa32341fd8ec881bf037c20383f11ded037e64d83ed1951001e32482070d5e001c30c84611cde1ab40ef864b1bc2393c3238e7701be43746cd812f1aca18bc354864503fa39cc31090c321925c5c1f18e7900fa122c5d1831f20b65c3cc6c8186825f1424ad74007800e081c32586af003a3a1a003c6a90d5a1abc09784d12262430cb8b97d30c2a001c74b44d1ae2e1544861920503fa099cc2b905a8947089c612412f840e1924357812e8917384468b85c31ce9120ebc881ab226111863548461140111b62018cc688c31abc257426ba5e216ac135445b8eba13dc1bc445986124d54b8188dd0b564fca12ad26f0a2e003e3108255001e0f8a223c3110a21111622c832e88373b7c65984091e510eb66de84031b6500ce3e3866d0066257a1c9c351301d031e41480c686e33cc46648f4d07ee5c5c78a436da2562164a4695eb0df2639c80c435da4ee45ec9228fae869f0d3c1f583f719310d3e65384031da5093e1278efd195e0fc476d433388021024657432ba2f649dc42f430b93c23a0a174ccc71e260fc477842cd859a3b8c2088ee8859b10242038f36815702ac2e042c9a666438a127c24f1d9e0fdc64a424f8806093a14ac315056503ee07d8bfa850f3ac464383f71d55095631183c10899093616489ed0dbe0b3211fc5c510b506361a789ec82eb103c790416f82ea03da0b5c6191ca239bc2018c7282cf1aa49f14145899a67c2097ce5d1cda0fc463e410d86aa19041fd83fd1e79038e76f80df99660fc478040db830602ce0588181130e000405880b301b660dc23085cf030227f4bea85f309a2037c07185a5021a064ca8f92d90dea0f044ad95ed0b1e56e2086c0b301b602c40c089fd02fe600c079924302be1b8468440e3800260dc2b997d50f6e17cc1c984e9300a064c08640df800205fc0c0980301e6490cc1b8461070617cc42484d10dfa2e342c3812f219a13a44cc8ccf0326532419598af275627aa06dc4c513fa036c50380df2e1a260c44e9409130d037e7fc80b081b702c40bf89e90166036c50180b10166000426885cf01c6051406f86fd0b0e0ccc2ef96e530b25ac206fc0b1028a13740718a0706f60004059818113fa17ac0bf84d102ce0df418d935f067e05bc17882ef028233cc2f38bf102d6225c44d898713f63e0c7ee80d5199e172441e80df0d6a0ed20b7c4d127a657b4c9586a5103a0a520b3c14501c6281c1bd80b3016206044fe85eb02fe1b840b588971f06261c4f889fb13e603547c481670daa64aa0a2c0b113fa05fc0a240e3816227f40bf80e3028b25bc8df816e81c7000405980b1030227f407180c3140e05fc2688145132208fc4c6824d19b61d749b892a913165c5c3e1818d02be41fc6c7424d816602c400084d1030227f411f859b301205fc389814713260df418d935f0f860eb419f95ed3286319435285e72dda4e948d9423f8002229cb238713044b051c4c941458002134406a940911363f7424580df0e26229a071c4d1301216f42cd98a306e21ac41dc85d100560c942a240df93da27c400084d10962122c3898cdb25525c6c4f540db84aa0002059ca01016202cc262817f01b6037c50390570e26261c11f887281bf1b7411285cb130e3dbc4f440db940202c4262817f050e281c06d856701c5036e50080b1016613144fe824d02fe0004503871709461ef4492897f130221b44a580e31bde4c2c37f87730daa4fbc4c481450996036c06f976f1eba26448048fbd26ca5ed4185933305e6262c2cc83b91ad1037e1ae80b10002173c82c8e9681b71fc483f8dc6816702c40c080b102fe280405980db01be2632059c0b1049a00e44fe817f01b6263450580d5140212dc52a800128c602cc512868d1d1e39ec26586c081676414af08a4301662912143c92f140909364fe80b10302093408e8bf101b6179c4c380010996503a126c0c3023a4914058818117e2261c6a0823f81aa27a2111c615016107d63b295b482db17cc2e7817d019a48f4b0585c10a9a1dac33c9611220e13fc30a858e828762d454240db808617cc00085cf03060e0c82b97d506b619e406d8143122a16642c9960b0b8205b43b5999c82db132c2f985cf0b82465c979876b0776049ca12414381b6010c0c190572faa19e44249107025d036e021818320ae5f5433c835b1092000406d812f2b56667206dc1832f36010c42480390be6000448a859304320d6cbea984505b20ba2021c0010b9e050c265816d0c2e17c412681832f3612ac0fa8fbd00860c944b79647047e09fcb0b8c1a8087060c1bf821900865e6c0fa835b01b6641422d996a82db) (q (ReplayFast.packedGroup 6 0x42698ff5026a0de4059822f0b9e1cec23f8469022e619c03081c703ba075414e41c781621a040e397910ba10a7605880b30002129c0ee999d01724c4425e422f837e0b020a8c60d0161005e058800109a604d400b810b02a210e4221830682a310640a94069816219f42e79365094218b200bc0b1026a000426985cf0e76038422083bd0776110c3418ff500d208bc00b923509f2054412f91171f66552a00bc0b109a6173cbda862d0d9a005c244422f81623fd422181350002134c2e7837708fe11a408b95432fb61744cbb8ff283573ddc4f441358162000426985cf0e7608bc3388135018206ac3989009094106ae0588001035617cc1834135816208bc38981350356149c00084d30e76060448a85f30be2281c2fe8133082e27f473690c50a763a1a117c22f016104d6058873b053a19c4389818106d60b2c42485270002134c2e7813324aa3eec7de8731201246dc3668489017e030408496b10bfa492c1bd85ef109e260c44e838d13fa051c09a91ba871b608c058429d853a0dac39d8717059702c450380390be60d4a14ec0b10356000426983070be25c5c7a08f3107e63c520d5c0b1035608be1b593112b52281a0d5c0b10e7600041b5852709a6113c07c86710596154449184370b32164c09980b3071a1cb41cd8117090e096c12f8645235206ac9fe89c10b8e5f240ef815f069208bc10182372a5e0d640ac8e471c1638f46358e390c7e4d6a117c209053a1474117439b821202c4000873b09a619c429382cb0aa210840a942cb816219c400085cf0b3e166c16581330e624024b5886cd2d750dae058836b0bc619c400084d30e7617442ea88490072248a1b5c0b10e76178c33884c50002134c2e7817d0ba2441439993b50d9a122406089ef0bce2c1c1b5839b11ba3dec83689e88bcf284c4478a4683c300e40f045e39d2e1c6c4f745df841a084414d90b486a70e341a945d783464af22eac0b10b9e19c4882860b0e6504ce05885cf0ce204ca2e8c0b1140e05f42e88f7513d11746058817d0302283452f902d1482067c0fd8a6c8b974dfc05845c58b8a172c6588401197d172e20484031e4d172631083cc8b8b3bb464b840f1db9010e02180b08b871c440af89cb20fe36aa2d7c05d11d116b6842949488cf119c05845ab81621104252810c8b1f65340584567821638522afc7411d2d154636080070d71151e74b8e7b091e39b22a2c05b1d6914be1fb8c748a2f3184add8e14804714dc01190d903f202d2286c7d12c01094e35482528a13193c07042ab8d3a0aaa277c35106de0e647d588df0b5651d2276c0e109cf474c62844dd98e60fdc73041f79cf631f420783f71d1e5c5c73640238d4a1a6499d93a503ee008a268c48f092239148e08d10897f331c79783f71e2512ee3ae97b506f108b6266951681bb104473140a981ba08b2050c0a901423fc2259c4b11f3912a6208840b18e1103663a8e71081a39f224fcf251db6101478f44298852127cc9084091e79127e20884071ddd10a62148cb8891710341f983ff1915120e3ac84bf0e7111f636080071f81038e1a780e288cf18541bc44618996173c2188437010a185c89485bd1fe10ede5d1913287531c5c78a41e186a61b04003838d1f82078442b4395b0d2178a1b4c36931750d4ea6f80070d810c7e1c78394822b016408a413bb1ce04ea184d34f03963f6a181c2e913f5017e24f805e85d314d40598a0513ea127c501405f80be2a0213bc6fd000108b61bc820f2d9e488a0fec26f11de0eca0f0c67122621ae20dec5cd0b321484287851f2d4102ae05584a8837756b438b8fb6836f338471e80fd1a21069e62f8de118a207846358829003a31ca0cac4b3095905fe231803b0a2e5ac20bdc341067a083414d8210822b1734049985b0b1a404a088c1ff04c901fe33886c10d7a49540c78482802f11f4824400788c239ec00b807f045a185400386af0c4245cc32481059cba39b41f68e8680ff0454003c0b10c2a1abc00390050c9201ce0dd811080db2f343bc8bca800f001c35486af0d5a18846f440479996101c77940178c921aa43578017008e03e4273806d200a06ec0ca406d98d2388c203806c808f1aa435780f909ce005c324862103fe45cc023806d8c2a38b2023ce2307da3892014cc351a9e101c69a40178c421abc08290c90d5a1aa400b905b01f2139c3228647233a138c22780070c96192431781df008e3a6403682e91912332464c8c5d194e1b14014920d114222a439b83a9204205ec91f406d9bc2015c7368e5d1c960a141f68029032e3a1c454962320423f546b5404780da01cc17480471de60fc478b4047808e18bc0bf8ea31bea3b4c90688a10e6e01fc87f8ef505721b0a0bfc04707e23c547568df90cd21b1490688a111521cdc4309021037a05ee1db87770abd041635686af0d52005c0ef905b0c8a191c32586490c5e37840db82671a4a3a4c72e8e992c6e3a5c01484bb04ed005e08286a9000e1abc00b80f909ce18543248ea31912101c75d4105802e041435486af01f2139c30a81b702fe1914323919d000e192435681a72e2e483c1a9970f20de05ec0fe82bd1b8907f61818d5701aa2de4a6e8a1882f703e4273970f03fa0af41818d570b0a05ec50c430396ee30147bf8bf683fb36d42038c4c834f1aa435780170c92069c0ddc46707f6) (ReplayFast.packedGroup 6 0x44e42d2416f822e002400590052f6e43245e0938703f605bc11746ad84461ab2357c223085e00c414686ada57a1d7c02f4655864a20ca311c53707df0fbc73845ad8caa3c42036c28b0a6e37ec6738f3300da2f222a7c5ad0fe1127e25e87f10d59047eae88bb9093d044e29b8113023e00c45df854f22fe054a304c18d1f5516565098a9d028e2a1224fd5d11b220bca241c385099d0b56197999f0659044e08f8537093e045c16a9119006e18242358595243a63241e696b10c42188c22083e30d5e40141ef80670ab6017c29b84c50c821744241832d0226385457a460987e6463c22045958b2a047c29b849f022e4464304844122f61ae2304c5950a6e5c5c26ec60909ba3c822cac5370719127e08f85370b2a48e403183f31fa25edc123849f205e11a435cc75900bd127e29b85952f6e047c1f9849f00be190435c45958a6e182424f454f823e14dc345805e893f32e429b8e6f093e103c03185371fa21032295c5f92f6d127e78483f70a6e3c8216ac1d508ea48920c3c763030d047e02f82d50002047c1238082823f14dc08780df2e2e047a16ac537090a000208fc53706a6038402e810b021e00042ca863f200a45cc2a7925322d60b542df85bd089619042b5811f2cf61ae424f8e8114ca29ac3bc8a6c823f11d47fd852b023e005235cc9fb0b0a280a0add37717ce056a35bc69f1d2517368e2825f0b9a1cd2357d00522e6083234fce8f0e7a3a5a335c6710aa103761fd80dc8a6f14dc02f447790461a9423b46699b6a0fac6e045b5871a0f82245ce4f1ca60fd472643ff988e31142008c48866732f41998c9487df397c1f78e4e80c301847298e7d080e31d21f9c3c9249e13cc12381d50b82003c1e5926f001216d21e4c903078e5e9c1e48621274211021f6c24703aa404a1a9c69f0cd1074606f8485005646241a9847502fa163402882470e9a07444fe83f304ce0fb478483ff0afe0f4c69c448588ea12142de817c87db0fb433543f381be27f4769847502fa16f431f802b021e024c02c8e5107e614ec6d8435381061acc2de91fd0c7d037e06f848b01be0d4c64783eb19391ab67a38f3507e63c621a9c0df07ee100c765419d833e06741a946a396c22682026c04d11550a5e31693a5052d12ce2f684b28d3f1a8c205869e8d471a8c1f983ff1d991a8e76b83ed1df11a7e33483f9080a3b2234bce1703c631da2dac1d50b6a002ccc24695895e12c44d0468f88ea3e92346c2470aa211f460846598c9a3fa22d9c4f30cb1127e24f85b308161004772468b848e0e3404187b48d13154423e99c28a2b091c28a46858c8e063c417466f8cfe59ec089466b9cc239bc1f58e508cd319a476a8ecb07ea3b82334c6691dee0fbc78d466987d6100478140b1acf6449a050c0a10161118623080b080ff01fc058412f825e02c2333cfe50161045608a80b080e701cc05841bd837a02c2332d735016117de2fb80b08bc317840584193832602c230dc61b0161135e26b80b08bbb17740584663b28602c22dac5b5016116de2db80b0821b04340584659a33202c22fcc5f90161190ec9180b082db05b40584443888602c2320d877016118fe7f380b08c73465c058462f919202c22bdc57b0161186648a80b08b0f161c05845798af202c2122c245016115262a480b08c2f60240584497892e02c210ec21d01611856af680b0862f0c5c0584235846a02c2308d8bf016106760ce80b084030804058460d933202c2303d055016117f6c9480b08be75e4405845f1b00a02c22f5d23b0161179ea1880b08bc7600c05845d1b06e02c22e7d7b301611736bdc80b08b3f5f54058459b8d2a02c22ccd7c70161165695f80b08b273e1c058458dae6e02c228ecf57016113b66f780b089a72edc058416382c602c2265d30b0161128695780b0885343cc05843aba14a02c21cdc8b901610dae49780b086c7415c05843079fe202c2165c92101610b062c680b08547166c058429d8b3202c20fdc595016107562e680b0838f167c058419f8be602c20c0c4cb016105f630b80b0826b1844058405f80be2802030c0611ca2102463940b9885202c2030c4110755017e058800109a6181c00bc0b102fa005c02f8a07016207ec4f4819f1409017e058805f06c5005e058800109a604d400b805f00c202e408797c114e902e627689ea80c302c4000805f026a134c04780e1122a17cc50380b102fa04d400084d3069611fc08b80cf1ef227a202fc0b102fa060400b81350002134c2b9859f0b261664030834b038e023c106821100be0c54a1982a3097a0d6405c405f81620604503817d0002134c23d8117019e3de42fe8a191426287c50d81fb00bd071e058800109a604d40c0859f00c20d2c2e88017045e0e144f5817bb3fa0c4c017929d04e658d2030c0b10c1a000426981350b3e0604030822f002e0d2c0bd865114e90186058860d0b26167c0c08017026a0004269873b011e0d2c108820d0ca205ec240806082f702c4bc786c713810186108820d065205ec15191f12a5e55a4ac08856802f02c403080170b3e04d40e385d1038607520eec19b065e08e20eac9eb25f6280a0e3c0b1002e0004269859300c23fd40e3860d0e765e3cc338152838f02c4000813509a60d2a030c0b1002e164c7fa80b30b32167c2b981350002134c0a8817d045e023c5b1834b0162))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc22480f7016a11dcbd28fad2c6e27ba143cef31e2e0fac799427bac1a18b2120c20f0002008c0e381fb00b242048ac809923be33cc1c381ff000e1a8431f850d30dd02d617980b53159083e0e381fb0046083c1bc897b042227ac0e381fb0046083c1bc897b1c29083e0fd846f038e008c1374209838e2f020edc1fb08dd00de111826e8047000401b8023044611b40e382a30b3a00c4185403780460a8c01b908b0c9e088c01c8a0110923eec1bb40378046088c23681c70615008e0a88223038e0a8c90e81fb0d0e0a34011974f006e083c0ed838b02f2082401c8a010e2e0dc2104c07f0b9a08220edc7350d0e0dc402a8a00806f111c0fd802313fa071c15196b1006e43f490e80c7051a20744118135044611b435980390482083c0ed4241886a27cc3e2828683b71a641c381db04f64cea107c0230a4e071c15196b1006e0a341118171199e261a0edc48903f21124c7a40f78ce2440a011c1c705465ac401b8009001a002c87e921d018e0a344118223088e076c1e2802301ee1acc02f818281ef09046678117131a26544c88bbb1315008e7ec80f7118e017c0118c65086a56c425a8bc51449076e11181c705465ac401b8135091200e4146820f0012002c87e921d018e20740a8844703f6145408b805f01ee1acc34c933b0b821dbc0ed82f3178a10d451a8a2b1412258c51441db83b609741784515888e060a245c4ff222d11b60fd82a3038e109a22ac6691b75111e0fd80b2841f07ec67981c705465ac410743818702057a205c1350b810ac6ad082b087ff0b040708181058201821eec449089618b41ee8014847b0b04123844681a30ffc11e835b098a0dfc10c956d0ce2102c22a95c701a240249bc81b52351115610c837f12de557c8d4940288176414262837f047a0864ab684ab207e596484f979b04060c64b3482c32c9e167c7de423d86b60ffc26282192cb208f4205929f04065e6a205c37f1f2a557a1ffc4c501e50fbe14e851c8787091c06b817c841f0a8c90e82230786083c679815f05d63e4441643cb9326281c4d292f513290f162348ffe87870f0c5e0915f061509be13783ee87872f041378bc107dd0eb61ff83ad0812103c6d843b384e625ec97f94f086bb3a3450341f78a1e07542e098112315021611182c1010a0a7404c81f686170d742d6830b0a5d0d767948f0107fa32ca185c3f50b5907f6b298182810b0004042830b021614dc0fe8152861714dc0fe829d01c507f6185853705820a74bdb81fd022d0c2e1858537053a0b04b8b805f22f61d72185c10f0a6e0a740718085000109e629b862304df122c1f584011cc5093e29b80e283fb01742da408583fa021402f41fd82a20f0429b850f05460a740ea86c10d7e19c43ad84690b8102161e1829d02a2175c30a40498992617a013c711049d006e85d875c802f021402f8027002e071c14e853701f2131404d860d0ebe0cbc0cd842d084207f46b78e9f1d4a006c31d80490afa3d0c1d941fd81361cec07c82791ada3a74024857d00361cec07c826f121221f49c140278e76005c0e3829d0a6e03e4262809b0c1a1d7c197819b085a30f46418c7f08aa18ec01381fc802f0a7404d808501ae071c29b80f90002017c05986150c1a1084197819b002e35c2042c42f010a023c8948fc30001005e6638f1300020c2c43c8907089e009400b826f1ce50c2e024801b2706009601281e1097d092e1208dd5131909160f08025048a328465683f519750916122840f07ee3c2a122cf2307fa3bea0f0c223004a331c78983fb1e7d065e0f08a0682ff05fc29f4025801e331c0cb84070049065e2368f2e804b088c79f400f801e3a240128ef0831f07ec12384c108924ca40c7862c804b192433a802527420f2a012c4750c925c5c7e8824700120f3416085f908c605f2007c687001e324c0cb8cb7081632b40128cc5242a30fc122847508c60b348028f5918ce092c29a8247042a17046e7855d219e312a122c65331fa0f2c0058009249e480428a4025832e32dc2058cad004a3d6408ccbc3059a19fc93b811907c6002412242cd88ea118c5c84025832e32dc2058cad0d0e1d8c012847508c64014633824b0a6a091c10a85c11b9e157412a8c4a849727f4922853d189500960cb8cb7100e1a1c8118c5923e614048028dcf004a30fc92782470231065e12582c123e6092c160921d18b218dc2ab8c4b0aaa3d642a581fb048e14d43439117184e40140108c671b9e4404456901d032e0a0412a8cc521f20f1212ac7fb030d092e1118cad2f6e30cc8bd84931985003e00782cc82330954432400f881e104434381191e3a003c4bd926312f638ac9229277249e5edc6e18f5908e63534880830b19f9003e208840f02323c7412382151bfa07c412581d509e61704231800f0c1d092e8f990051c56039c67e82470a6a11d423185c10ab615747ac8dc3058a440445888b3112621ec88e8e831b0a353401d85c9219104662078223049614d416085550aae48747ac8dbf1bf622fc80280450c6e07c471382c5220222b4458901d1126065c88e81490502360408c97a88497088c4bd8e27084e0a8c28f8f2d2f6e2f04861917b1a8a36fc7ac8f2b04960b143fd8a6b06ba2a42213c3e107be188421342cd881e1a1c16682231db11b0e21797a68d730be423a869d0d664d3c0ac8be705e6) (q (ReplayFast.packedGroup 6 0x133406c875b0d3603b42f1890506860cf442a806b01ae005c21b82b1022e1d9c09a85c12442089606081b1178a36540daca350bfe28220a3c19f028a1a9c0c986b500420cb406c869b0be2178c26681b50bd648f41a1833d068a148c1c883312a5608940a385492211089635a8017120255aa0dac0d90bc606d42938390836b051434d80d901da1f7c15484cd0eb61a9c31597c90b8e067c35a85f10bc6051c00b941d0a4e148a0a3c19f0be213342e8810b335503662f18145033e1a9c0c986b5120a17c401084cd028e033491e838f0e46171cbe492bb0516047419681bf01b205e4b0895d72a4e04e4a0e95c1178a034c72340d9a98e251406c8986828f067c0a286a703261ad401081b5028e02cc0df4147833e05143538193036a057c35a8021028e08941968d94844b051435380b3036b239c0c14147828a1a6c266814101b6035c2a487df01d90516266875e825b067c226840a81fb03cc0ac85c30e3a34b2056ca552e7e29aa055ca05015627ec4b689f481572a14b968a8a813b04d4055406b8ba20002010c1b5013a008403591dc80430be404e85e70e26477436a8021015a04b401c8a0509de27d2056c31b045a01ae303864d0bb9008617884cd00361ac409680211f1a02748ee85270bce0e5436a871305f201ac0a38a0680d702742f387130a4e13142ca8a0680430084293809c8043006c358883305f20084266812d02be281c0a28b7b044a27f4056835101fa01ac1cc83bf1375089600d86b110660be409691dd0bce1b54389814789de2a4c5688147144105160a284c50bce1c4c2ca414593fa1ac4266875d0e2608944d440fda9a62622056c9e713aa534c4df409d8002190430d80b3038d008617880ad028a098c7c682b70c3601442de86b1003613341319925077a0ee423a80f913fa092411685e7072a14642c3847f12ba1d84176966101fa096c13084e50042077c2e940218bce1ac400d84cd324a03e44fe903f0552471427290351f02027400d87f91bc20b246ad802105ea39846ce90e71c250bd617a83a31b410bd629d8131823604c473442ed8d62006c266992501f227f419180fd2a4e139207ecccf08320e5c2d880fd0a710ade0a280ad04c63e34358801b099a649407c812d045a179cc3491450e1e4e94a24876d075612ac0e3817c84c71ac400d84cd0b9e098c1499449056e5bbcc34878c856f006c4fe84cd045a11fc2f382b709ee065215bcccf0832065214bd34f052d0a4e266914484c71ac400d84cd323502b60a280f90d62006c2668945015a616c0af80510106185c13185cf2dde15d45da85f484c73e341d69924815b03e44a286b1003613341e180ad2082676c21c82b7075502b626680f9003615e435893a30b9e172c1eb82ed01c2098c056864d0459098e00d94b70caa060a056c01b099a02b41c68641025a04741c58293064e1ecc046862b045a098c9a1821b0e1d0bb600d84cd0b9e1ac41c686410ca615bcb778ec5199d0a4e7cb829f052642420a2c6b10036133417682f50666051422043adb0b6057c1d5805102f90cce2e78653099a006c2bc84190062172c1d589fd02fa01440af819485eb1ac400d84cd087205160a2867b0bcd0516358814485db0bb4178c64100010bb687785e68593006c3fc8cd319d60e8c674420988ea1222058c01b059244ac05840ed899a1d7c3ad86a701d907ee3f886790fda1db417641db9e323cd41fb8ccc818f08a433340378036044c0189081018e00dc2fb80b2806f0004063801b022600dc04181c780a2060a063c01b0226544201bc01b02261a54018801b022642042fb801b072e27f2011cf011e221004769401b8446008c41388211052071c0fd87f9018e1cec0ed803712f6006c2e282f5066608241d682f1081e102471081eb07510bc61788cb28413082401b43338c6a18cc199840f1db50ea632f8693127a440217ac0231052076c77780c703f6071c1118023105200dc00d82d1004620a4151c2231e51006e02e801a806f008c41481db038e00da0edc22300460a8c0e38829018e076c236830a841f01440bc41db81d61d7a063c223004620a40e381fb0546031c0ed820f257a11bc20d81c703f6031c0ed82a3041e4af4237802310520bd4201824085eb0bd40fd81db08de008c4148cc085eb071c0fd80c703b60a8c10792bd08de008c41482f188020902107c1c703f600241f041db83b6088c0e3802310520c2a0edc0c70446008c41481c70546083a063c223004620a40e381fb0546031c0ed82f11e5232cc20484271dbd0bc6168842704810b4620184011981090664c840f1ddd031e111802310520d2c01181c7044620a418581fb0546054413780c70d5e1b0c0188625012626848e480110916503a107d8d104dd031e185908b04dd008e1118022816b030c1d44023841e111c0e381fb2e2e02d44fe80230c3a2652011c1fb016a27f401c81c7041e5c5c40e802306de031c1a880e3013209040ff86b308aa0bcc1688a01254626144388399057a27ca063c1fb041e02d422389fd05e200e41b78a01038e008cb8b80e301324a8c4c28871040a212400082a3076e031c5c98a0522e21802178c1fb038e5c5c09686b3134a026451e80c3096201d464d40b58072083c0e3800100be008c0fd971701c61acc29382f50d4a1a64424881d1046043c085863f090e) (ReplayFast.packedGroup 6 0x5dc66783ca805f077c0b782e5013e0604110862107ae0f6c6868035271a0c1c2df844b01e203840178091248248a4add852704ea04a4a7582d702bd03c60ef862107ae0f6c01a8d0d0d0619fc33d81810036108c0789181035a06043ae812386b2048a078c1df271a0c1c22585bf030251c4078832f065a0694a7582d7230e0052078c4c50b3e5e1c4fe80f11a36047466787690d460f4c15087bd1e9500d66868181073618e49f280350562112c0d981b10036005414798af02520b5c1c0832c8443077c0b7818105320b9431686510736088421180d71fea0c4a110c22105610a6623a829885cb060423a8675082e192c31682998892182c9c6863e813f05bc0c081df013e0b9417a82ed08a2106414c805e85eb474c33080e085db0b940b7818103be03041ba8497333a5ed4341856704cd0b960ef82ed013e0b940b7409f82de108c06b809e85db01748e542e5830203842098e1485c718b49fb81b085a7158c3ae416f83be0b4c63d816f200a0c4a169c16f200a67f2164c0850b4905be0ef97170cea091c15f864b02dd0afe35f82950d7905be49b90052a0d003e0ef800f2e2e091c164400f83be0adc8028475001e14dc0898e150036021415f921d08d61ab429384c502de0cba007c1df056e003c23882e5243a02140ba400f85a6003c0c2c75906ee2802007c2e303be0adc1d3800f200a38542b1917705ca134c01e81b130ba61948cd8085030a18bc2c985bb2f6e491468d81790d3e1a8a172c1df056e401462842e3a00a077c15b82e285a740140ef82b705a60b8e32b8c5085a745ac004801122f6091c1e683dd205d0b2688782951d850afe0ef801b010a486c2d2417582ea103215bc05d22e90ac689480e08553006c90142958036020a06fc43b01bd034680d80d12dd909de06b85f684c70754042817c82eb12a40ba8c72847f14f412a422f9cf6157c74741f58516199c0fa422d8a0a3a1a114c47d0cd617ca112c6750aa1086e2b1838d01650746250818c836b020c00041a983a200020b3c56302fa020c0ea80d3079245fc1a9414780261ce20a2c0310126016c04c820b243a03644fe4143823a057a09dc13b028634c41f88d3882870fdc2018d2e827730c461783eb185904b61a2972a81fb158c08984e281b30b041f640d381c20fcc22040bfae2e176204ec68d07fd022e03085d90cea1972040c0b300861bc438199c480d7483c2ec40538b4a044a00bce1d053a4462009c013011600840298329002e067c15f819280a7020435a8013002e014c13b8fda80a7178c0cf84cd00a6035c83785791685014e04086b5099a0aac3ae806b00a6004c0458017033e17c42f180211fea0274a9991c308f608041b680fc813b020435a8013002e058c96a87e106120002040c0130042022c0cd8e4a80d7014c009808b002e067c2f88021099a01ac353869b0d6a1d340c9832f033617cc42e8499067a020400084750dfa06b423083c3178a0272056c4931a4d02ae247849b1a510206264813a80d7067c2f8801300a6022c00b85e3004201ac06b808102c60ca40ac822f30d6145c2b2809d82be1c4406981b51b550206266875d0e4e61a400b819f0026022c2f18855000211d437a86fd0df24d3c84383650eda3472029c527002e03343a6838f247a004c045819f0be2133404090410a4a0b9402984e90de6193c37b8365013a10e2029c19f0be248f404085252082178c8a780210026022cb288017019a1d34391838f099a064c95d901130b60364c928379025a014c37e8fda8103005c066874d0e4e1c8c1c7923d0026022c0cf85f10bc613340bc95d7010218b495d876b01b2649422d8135282e10f2040c0cd0e9a0e3c91e85e3033e1bcc32786f706ca029c1a482fd05a60b8c8378fdb22c6116a009c017033e17c42f18021099a01ac06b8081019a48f41c790a906ae1d3432c80ab032613a4327865106f2004c14a82b305be05e4293916280270334391802d27125b4c009812c815702b40cf85f1002e008404090a9247a1edc066874d0e4e01ac06b83570116178c26694290fe6051c3b584750a4e170419a868f13fa5eac1bc941701e202aca07941a815702ac50140ad833e005c0108081247a0334393872300d6035c1c786fd06be4b4c11f876b043604b2040c06b0116005c0cf85f10bc6008426681450d6a0894047875d02ce08bc04084811fe64714116408180d60514112808f02ce08bc17c86b5099a1d743898017055608a4c34819f01ae15cc04585f10bc6008409a80010dea02b405f8469066a421c27580810bd502fe17c875d0e260de405f8ff52f56028c10685c1053613ac040c367010228645088a213176284a040c143035202047cd98b51515050e0a18a9c815b02b450f422f811e1ad400b819f0be2178c2668bd1262a08b61bc8e1d09b5059e0cf8193062a059a112c06b01ae036a0a3c19f03264dac9ae87f50fe617ca0a2c08b002e0084000819f0dea064c11740ed826a655a06cc335079d02fe22d81168117000405980d70ba1005e06c84c501b2051c29384cd002e022c08b80bf0001005e0cf81450d4e064c00b815f01ae01aa00bc1450d6a036400b84610001005e0a286a70d360364076862b002e1334c258147033e064c35a8021037e0cb42f18905022e08940004017828e067c0a286a703261ad401081bf065a))) (q (ReplayFast.packedGroup 6 0xf5436086bb0316420c500839b0302035c33995c3287a131c11880b3073603044fe81810086077c02b807108a60cb402a835d140e594c73a8c7901fe06aa077c64b0036158c8fc80db8ac610b404f40b79402006c021802f03be1cec06d80ef016e39940128e890302192c8418e73091e3a42077c01b0086077c70a86c101ae02cc02b40b783be194400d8043005e03bc0d791d3230202dc09191a681df077c042801b005e03bc8d492070a8d03becce823303be010c01780b71cc6134c60f8e7129d6123c2488e8b1a3619e413087350b3e114a06dc0430d0e0c4a05bc3790302259a03dc73b094a037c1bc807b1bc201a405b80bb891e31ba05bc1e301f501ee00d81df2352420c63b8e170c965412038c1810086077c02b832f065a0e141398f6d005e0de40388487287a541a038c1df00ae0cbc1968385008609cc7b68181005e037c06b83790c8a46a48d38195225e0bdc0388171017501c60ef852719e6479ca834069856a378202bc13300ae0604021802f00d2036c03881cf039a01ec05b8a0080f7077c03d40db8302010c01781df01de19f40e6807b03be03bc8e0818b1bc230ac0f685911c7901ee1bc91d900f502de0ef818b234e2ea46f081ed2b3e38f2038c3851c2a2f1428982650c9619cc8db40698086060403886ab00d204cc01780db03ce03ea038c069008600bc2c7818103be01c4a7d93570022002405b819b01b738ec06d8e3c816f04e4ac5407180d204cc021802f030202dc500823903e601c42478e8a80d3010c017858f0302077ccb580ef2262166406b8eb5210601a4008848b06f104ce0218c7c81df077c70a9231178902460c08043005e077c1bc807b1c2a0eec8e980c100d1015e0ef81bf00ae06040178e3b1c7a024406dc48f1c8902460c08e3d005e38ec02181df32d6024421681330c9613445e240919c7a077c2688e1480af077c0df8181008600bc71d8e3d091e391489881d721063852021c1df0366010c02b9163005e054a02bc5270122036c0ef804300ae03bc0d9875d0a8a161c274924133f903be0d981a5013d036e048805f01b5015e02b809780360b22048c1df0366025c1238090813f008434d86a7013d025e04b81df086e02640d9802f0216054a04bc1df036600bc04b808501ae026435780d704dd025e12381df0366024623a817c80af044c04c404383be061402180570122025c217817a812f025c02181df012203bc02b8113077600849d2832d0216065204bc04303be0244077852d23a600c40c28c6100b6146404b419584ce0e1417d417b821600c40ef8113012e006c04290f921ee016c90e85e9088a3182077c05f0123010c01881df005e06cc04c83b50122549c21783bb04ce01649d293fd020e27f40778194820f11d41e140ef8906525202bc4c506fe010c01881df005e02641da80912a4e10bc1dd851904ce01649fe84cf0ada02ca021c1b9005e077c0d981850872035c059802f03be06cc0218487020e054a021c1fd03be0614077804300ae472ccfe40fb9c1e123c70c404383be06cc0dc802f030a10e4077801b00860cb41c2817a808703bc13385e903fa077c0c28c612d364e3432886fd07624ff41c5804281df06e401781df0366061421c81fd010a006c02d94e70c7e16f407780fb065e066c11081dd068209a4bf982cf0dfe391c0db89ca83bb077c0dc802f0366061421c81fd00b6088400d832f01ae539c31f85bd030605e40ee94c72006096417042218716060a07dc05b0a66472c07d82b323ae1934bf98a611bcd03ee196838505b60a42077c1df036607f402d94e70c7e0ed40058533239606e401781850872035c042801b01de470412b825d03ba03ec8b484d9053e3a6472e8e8f1cf633bc74d822f0cbe1fec34840fb8566193436491510f561a04a3081bf225608e407d8e4883bb077c00d81dd0a3228020fec1b90a32017a0dcc1df013200bc13c8185836606940c241b38a6e060404c41a588620a3404c8085022506160d28133030a099cbd28677070a06e20c2c1070c7e16f40c28fce834b191424391fd0c8a43c40c2c4370c3104ce9d293fd026505be0cf85fd29c102ee133838504ca0d1c10f8f9f307900d622081810b5500be0b781a503be00d405d8185005e077c15b84150c32110c6284121824213fa0d8c0510c3106b61ce8949326906960b7803503be02ec0c2802f034a06b42118c50835b0c1c2de8618834b060423a83c31fe9061633a8417060e0e6c224998b234d02ee01a816f030202ec20b84210909049623a862d08921382090c32d024a04848c98444817706140b7403583be17ec0b78035005e02ec06b8ff518a106160c080130eba19ec28c99f0817700bc0b786190886541a04fc4750c5a4cac35d403582de108401780350886186201ac9372a0d00be0b7847503be00bc1de91d3006a11ac05d809f048e0f64ba6409f83be00bc8e980350462030423f816f05ca027cc428c1f051e61941de83bb082606141719109035a077c0d280210bfa135439a41ad8b0e569c190908d062e1cd20c2c1810cf606120d2c1fd065900d60ef802f23a605bc1dd818101e20f5c01a40f188ea18b4cce88f0806b077c017816f05ca027c20a82b7030200d4a3e8618806b077c8e99885183e53ac11986fd1f46017c01a837d03f900d64fe818103be0e8419681830bfa) (q (ReplayFast.packedGroup 6 0x464030400f9ea2380cc408d88800b000c0308da5007a14f44fe82470ada15ac87584f909a6559407381e1000a63f47c8800f001240148b58047198231a425c863110020ea2023c4111c063404019ce310c7a089c0524005807a14f40308581000a00ca01ecccd08223d4a019c0330822332c62e8c4130f20662019cf511c0634046c4822703310016432800f200a00142088e31030e3d42002ccc1199608fc63440039d0e000c1e885d90ac636941fd853b13fa091c344856d0cca277440f881903be332c0bf8c41042a620409540038ac6369400180050066176401d803d1afa37e402689fd095a11f40238310809b3694344856d13ba011e40c81df026100ce0018009202d00160018009202e3c22001ce87000a000c20380bf048e14d42ec92051872158c11286751b4a00cc323882510321af42b590eb03be13ec2b08ccd19121fe4026866d0502434c09e8c408067101c05f82470ac6176411284c10a6a1fe433a81131b4a011c2818271122e1cdc271900508ea063c0058c690ab644046664005ad620014332850513f900168c796b108c617e4b8b40038ac6044c27185630bb208943fc92051a6e369464c80450cea11d480297171c4614d4123818f0ab6130477a800b0066440416288b11166224c43d8149000a3a0c001837b096601da067cfd12e2e00241c696b0811f023c23040cb80ae03842d7843881870a742bc8ffa81831864000409184de1d7c0d181bc81170a9c91e408984de088c1f440718ac609ba017c0c313f9005e0178053022602240ea81510a1e170419a856300e2005c952811681130004017805302260544c08802f00a6044c0a8850f010a1a3c038851f0ac6045c2628527019e1d6c14580c30112022c10180912586293c54e8a1b0bda07bc9f84091953a00bc59f822b15ce2d0422c8b0c8117158c038948f13da0096012843f07ee128c6f0408984be4df2038c02f00a6044c04281510ac60224038850f0a3e14840459191040e0814b0482b3291e168c0618091149e378415984b505060a146e98d5e81231314017856317da2ef453d84b4811700bc0298113010a01c4287808902a2168c144407182160f442b1826f005e014c089810f010a07fc03885630e9a0aba038c0c30ac6099c301803587d6123c2488d34805f006c01081128017002c0458035005e03e4021c1c70c3100be038805f0116010c005802f030201c40ef89a101221c5c060996b1d2d030601a8071012226544d081df026e56144d24091940e002c045819f0c31022e03880350016077c08980910d0e1b0404589a1132a00e434a81ba817b1c5c01c408b80e2077c04880430622002c01780750196022c05e802f00e2077c0218091062201d436080cb0b36030432484d30d7a19dc0d340cb93fa030c65340c18016010c01785d8811701c40ef8091006a002c021802f018211c404540c1862215b42cd811301be5b0c0c18171199d02f605e80de812300bc021800b0b5501c60058043005e01c404840bd8b36172c05bd6c303f102462b184dc80e3002c0d8856308ea0f0c00585d10042010c017856308821a6c06f8649024a11ac14b934f0b1e00d40ef807122565a2404185db00f61c4c0c180c10bc202445d193572a0d024615982f9140e18240b4407b8ac61d6a038c043005e002c2b180df077a077cccc80350042066c19785d108821a6c3f68649024a11ac14b89fd067251ac5e24035816600d402bc181020d00d601a800b008600bc23a81df0166091c04183110ada04740be814100ae280403a8197213a04ba02bc0b3048e002c01a81df0106010c03f8a01032e1c5c66440358086002c01780348017010c017800b08ce088c02b80ef00d1015e02b80710305015e034800b00ae0eec02181df0eba161c3af936509cd015e03483bb0086002c0178b510036077c02b832d065e09cc1c3807b0f5a474c68698af2c6a0a6c07881f932fe074c189407b80a2077c04289cf0d1e554a038c0690016077c0428071098a004c06b801b08ea054428c875d0b0e1d7ccf8867d012249e48e986f908d259ec09085c080e3149c00580430f5a0544034801b098a015c0ef832f065a035c00580850086474c06080bd022e0cc427f868f26fa0c4a034c00b008600bc185400b83be021400d8043016e01c42b180db00160474262807b2d624434b2c86770ce24eacb7a849300d102c64e580d50195002e0ef807101b6158c00d8043005e002c338910d01c5002e0ef807101b6006c03d910d0ce619dc04296b1001643f4b618097048e02c42b180b7008600bc5e296f5065a0cbc22284b12d0e2dc48c98265139e055c9ce8335022e4eac248824a80f7077c03880db0ac6010c01780e280e3017c0ef801b0d8206041ea80ff00ae0cb405b8043024601c48d58a0100f60b741b091a709bd01ee0c08043005e5bd409c86d500f501c60ef801b0d8206041ea80ff00ae0cb405b8043071205bc32281332dea01c42ea8a010273378434b873f00d104ce16e81628247077c00d86c101fe015c19687b702c6077c00d86c101ae03fc4fe8057030202dc021802f02465bd430981c0824728040ef801b0d82035c4fe84b706b903fe0ef801b0d8203be06b80b2816f006c07f818b01de02da07fc1df010a010c017856301b6487407140fb823a46fc86d40ef8daa192c00d81df01de) (ReplayFast.packedGroup 6 0x14dc1548152808f185400b86631f8610b430c4041ab8662bca1e40178046011c00b97170081005e00b8537009b106c1688240808f044c020855700050106011824f002f010400b853700460c2a020c11317aa000a00bc11300820b04b8b80410226017c16080171cd901160af80028083017c29b921d2d860a34481948f022e01143ad923913da14dc0204045822604d400d85a5078a154c0014041804a375201ec03d1d4a02ac757403d8a5202b475440238046044c02285370046044c0858033083200da019c53702a5008e0858023009a124469240238046108c73640238006010401983a70a6e01341f58047004500ce00180411cba00cc01e404180b2006c29b85570081013629b8e7a808f011c21b83eb1cd9011e0898045811e000201bc05f0002032c3ae400f8006003c01ac0570001003e4fe8003083e10642129925009d000e001802d001e3a3c72e840504463a1a001c003126e00b4111800f020900b6007802d04de00dc001802d00ba45fc8b9916b2ffa281c3ae8a010d2a04fa016c003126e003c0828003006e02641038007040a0004007801b02a200b408e80b3025a0e341db947b006a11f4b8f88e105863fa4c968287281e272a01ac0b3023a00042cf85710b7e4f9431f80f7325a229c040402d82a600dc0c18001005a48f40018099040e07fc17981510036003c8e491e122c205dc31f84870b7e03dc2b88111097a11e40ac8ec6805b00dc00180990306006c23a820703fe003c23e8673006a47248f0916102ee00b431f84870b7e1be43a6934f02221d9423c82870a62272c35c84b11d6500d6339801b08fa00dc00180990306081c0ff8205001e083c15d838707161fc4af28fb9071a5b643ad8035076e1ae47564037800600dc29b916d00be24dc3ae40418b6a014a01bc537001e000c01b8f010046000402f810f0216121c6a0874d09263c5201bc537001e000c137810f0216017c01a874d006d00d601a9776806f14dc157400f800600c400785370226006c47d80371cda01041c697a7051a4874075859d054a0d2c087806d07ea3a3a020c003001e00dc01ec02f1cd900de0898de3006714dc1c686ae801f003c0019511013200cc1038e6d1d1e0fd473d4033800600c4049805b013200cc0078037071a0a341054037807a000ca888033001e478c6d28de1006e006c47d85a5056614040208d832b5e3cca020c02f096235f47568283132100de01e800300624724a888099001e36942bc85b708ea05f40cf8051006e27f424f80452ba2490a01ec00300624724a8892150126016c019800f23c600f487e85f722ce27f401780471e2d00f6001809300b6082c04c4033801e000c018921d20460e34550803d013254448e4852113fa081401985d1005e1d74c34811f0a9e12b201ec00f243a0e340018095204600c46d280992a224724102803d005e1d7430a858730d23c047568e250962599c15e89932d3a047a01ec003013208140a29511012a003c6d2803311f61a5487d8eb280671a541cb400f8002000c018809300b60104008809903be544411193610ac636942278473007a00cc33284d3079a3e445008e87001e0fe42d48cf71c4a37e478990ab03ca228478a8737272644c2007d389001d00ce11180032a2200ca023cda50aee15fc29d848d1c4a0c3c6fc4045acc6354201ec0032a22088c1468665006708b44fe40038006088c00fc0031b4a007c343830b00660114659840119321a1c185801b007a169490e85350aaa333480283e318a231a487c8255199501166d28409081e3b7c8618f35008a4e7c7994045881e102476f803d243a37ec0f8801b0b4a14d480282551c5100f61c683de8067007c343830b0006369432d867b0d0619fc2f9803d0812103c76f8f311c523cd401981eb1e66440450386330ec61fec45683a90e2a23ca01ec687061619fc341867b0c5232cc6648c69199a10043a08c990066332c31987fb075201a48118c5080671884314801b0a3e4ccc3d585a5078e132433384692435007e00f8cc10006006c6d280010066011401e8ca7200a3f44b8b90c318d2010429a838d199a0b1488088b11126052408d8ba3188100f600f8cc10006006c00080330aa232cc1e8802f069e091c1c682430c92443402396b1243a5b0c25f81f50296317461482271fd2295452b8a4d0ef2332a019ccb30ce219d405d8cc8803f000c6d280331e52007c87e8d830002033c780803d1e6a011c314867700d243447144047819e006c491802f048e0e3412180b70ae100f600080cf1e02192400d93af0ce611f40178247071a090c2a691172d62487479781f519f6052c6fd82271fd2295452b8a4d0ef23cca00fc0030036369476f80e3003e19d480297172186432471485351e6a352c1628001008a440401e88b101aa6502022c1df0016189435f403d808a0942019c033007a100c72e403d87ee033c73640338002100c120830b0006369401997b722f6354c249837080670c2c123838d0aaa152c88b921d1ea60cd46808e03200a00cc12240038006001626e816b02ea5c5c123838d02fa11d448140039b4a000c030800519723cf41fe8f09007a3d1c07e846308e211cc80281e119fe38b40f59101115a22cc80e887b21563a0c6ff8d510a56134a01eccb907fa3c242b18113059a138a002c003000a00f406e8354807b)))) (q (q (ReplayFast.packedGroup 6 0x30400e4023802e017c00d8023006e075430b811d0ac601a4079806b02860cdc2798735000218645f18a012486015490c802880d301a401b801b06760d8a034c05f006e185c011806917ea01ae035800280d301ac001801700be00dc30b856303aa008c0a184f300d60364039806910120712039c01700be00dc011814301b2047486d86170ac6006c1d7857b047a1ebc41985b30fb21502035c05f0036030201bc05f0046006c059800108ea186408e817d0006436c5f180372d623e4424e402380be006c05987dd106620bc3428001004618648df85890a221d9c3d940698322578a02fc247016601a2022c563083a0892021c6b5003d0106359801e807b006c2d2403b802e088c79a800330b6420466681db081e43747a9401f8076007c1bf8001007a161cc4b82192f360104161403d802e007c000971f023a11d401e803b0bc6158c02180450166281c123817d0ae6017c4c689a3131226944cd898b13260dcc3bc83050f7e09aa02fc01f000202cc02b84b100be005c00f80010166015c04c85631965017e00f80010166015c03a89ea8087007c02182f10165010e4f5801f237e00f4000971f0e22002c5f380b2807b086c00fc0170ac6007c0e38262803f00ec2f18a0700be000400f805713fa00f454d802105d100f600f800100ae27f42f28563007600f40108043065e0cb41c2806b00be0be40c680730c1224d438987550daa2ce40d68b4c80e700ec2f18a0680d3005c0e3405f8076007c0108043065e158c8a280c6808727ac00b8e4b003e00840218995061a268a021c03b003e008402780691c9606fc139957d0002015c005862907ce01cc00f80570042392c0df803b007a013c1c5806900d6158c07481710086017c0804073803e015c027803b0042392c0df806904e655f4005862907ce0142035c56327ba4514c3493ca80d3007c010819b007a00ec2f18001140e015c4fe858713da27d42b48a0280bf005c01d85e3070a47dc96b94f1180e1d94cbd4043802e00f400f8563018a53945a8403d802e007c02184210079010e00b8183002e007c01d80630e9a014412d825f07160084021832d065e0a6c15c8281007a00ec124806b18fa3a4c70d80691bc1010e01d805100c6097c00f838b0086035c0b889fd003e008401d85e31b4a017c0fd80e480d318f410940638ac6151a02fc2f905ce066a028c56302a5010e00b801f007b010c000401f802e00ec2b18099003e060c028838b007a017c06f864900d218a433b806304d901a632485630d7e0afc30b806080c7005c01d801f007a060c1c5805f0132158c06f817100c627f434c86730cee01a422e81bf0671018e2b1868a80bf483c7e88063041d00f600b801f0ac6060c028861100760e2c04c844101a6401414a803d00be43240b886290cfe590c034800b0cde28ea02fc017030600ec1c585630132007c220803d00a2034c14a900501c21844107951902aa157402f832d07c6487433781e915e900f692297b7041d007e00b8183002e01cc04b801b013200ec2b18077003e05c40ab832d037e00f40d087292219007e00b80990ac6007a03bc01700e6158c04c830a80e7005c04b80990ac6155c00f406d8ac60f0c8a283e6808b005c0108044807b158c19681bf007901ae00b90ca80d30cb41c382d480c3007400d890331fa20d201dc03b023a00ec0288001052a280c03080010ba2281c01d80510ac618440b289ef059627ac502830d072501864fa8017008e158c03089fd01ae02644f58075096232ca030c01b140614d404b8013010a006c4f58a0708be0744181405f80a21a3c2c14047802e261a01dc0170076060a022c099008900ee0598001002e015c04c82470106158c0799243000630e46a5855707ee3502016c5630fea1d34284401d802e006c00e803b008e11041a9803101260164016405d802e03ca023c01b003a00ec023805b87d25e7c0014047894a00ec00e801b021900ee01d9245000500ee00b804700b600eca88805d23be18fc000405b848e011c00d85b902f9014e00b899a808f00740238003002e61442b184e308ea091c2ae85c108ca1adc5004047802e007400d8563008e138a01dc01d0036011401d8047848e11d40be80030172157490c403b802e138c069401d802e011c00e805332c6016c271807f001600ec11e89fd2e2e28e405a80388077005c029801d32c6016c271800b008e209403f801b0006483c2ec96b1007628e401c8a330e2e36347a085071eb5016e00d80470009014e0238044809f005c0c140458036158c002401d802e0be419283230d6600744d08039132226541a680bd3265007600e80470036001418e804700060004027847317ea526200ec31d008a014400d80470406000402d801d00a5016e00d97170c4d014e23a864302f9013e00d8047048e11d40be8003241e01ca023c017324d00de00d8033817201ac0014023800208d409b4015811a021c00a40178002005c26289f4802f00cc36a801700be004c01086f90046149c50389e9140a280c4fd836f0bde496cc9a8f9b13e625ac9ea82f92c8227ba011c017053a017c00b85370772008c1f780370f2a1ad404f4023802e0ee414e84750a6e008c1e180c300fa4cc2019c53700be1d6c00b805f0a6e18543388047009e163420b81090065013e00b805f0c1a13a402381090c2a) (q (ReplayFast.packedGroup 6 0x3400f800f320a060a007c0050012003c008803502bd004600080170036003c08e832902b2002400689450ac600640db8986801f005c006800500860b4c004801f0ac6070c007818302e2055c0a6924b0b2e087caa98015010e0804106400f803e00340e1800500fe010c18c94db1fb50036006800f13fa004400b80af0306004c00e80008027017c00b8009028200142f880130036014c4da89b905fe26b200ec05f010600240b880050026006c00f8563199e023421783070896554c3f884bd1d35004600b805f0022003c004800d030605cc00285f10086007c2b1801d042e008406495f70126058403f82d3014608ec81e94fd09fe03b2010c563001200140218011003a085c007802100be020c23a8009000a17c4021859707ce00fc31489cf0b81008600b805f0012001403e80830be2010c009801f010e031434789cf0c52026200ec05f000a17c470e807e8023005c02f8009001a060c0b880050ac600040418cfb19a2004420a849119ed004602f856319f600140218d010106113c00f81df19ea1f2c2488c29084633da007c0350009003600280430026158c03f800d01ae0f0c00e83d70131003602f801f0012050ca6d8319000a010c03f91bf1fb60bac3be811d0be2006c006871105a619f4032833f09861682006c00d00010026000805f000a010c03b82d3004204d4007801f0ac601f404789fd00120f440438011004a0a4c01480270206341c8434029800a010c009801f04c2029c6078029085e177a012c05f000a17c4008800f0026010c169961b09fe01fc012800907a227f42b18027066a00a60028043003e158c1bc80a10029004600b8009000a003c4fe804305a6158c00886790e525844013cda50a863cd42488d588023017c007800907a2001400f808f008601dc01081350be2004c00d862d013213f413e85c10252009c3f890af062a026a004c00500860b4c0078e6d0cf6002400883e68013017c00f8005008639b40078021084601fc03e8135005201b47fa8009041a0844c559667062a005c007800500860b4c27b80210846158c6d299b120fd00a6002804305a619ec03b8146804f005c02f80050a3201fc37c807d00860b4c2f8801b003e158c2df844b08d20de400a937704fa1c4409499052a1260fc99e818304160e2c12f8178804b0014009801b0049003602f80050be2010c009801b2bd644ac037800c804b586c93c401d800a010c2b1843933b601aa007c05f002e158c00280d70af215ac007876d0fc609dc1eb84d700ae010c009801b003e01fc169809926d612ac0c1838b041e52d411b91c52bf5003e00e80050ac609dc1eb805701ae135c021801f0c5a01fc1698093001e00b200ec005008601da002c05f0036007c2b18005004a000423a8083011e009c1c6801d0efa0c641be91bf067e1c445f38029212612540e5854d04f500a623a85590aa60bbc22498de803b017c00b8563000a009c1c6800101060474001855721b6025c00e402781660012012c2c7000b017c2b1800503aa05f400b805f003e00a417c801b004a506c0c18027000a02244fe845704e607241c383b3239a00bc2b180030122000478081711a82124c78a874d0a36604489180e28053005c0138005004a060c0148089005e27f40158003006243741f282d28063005c00d8ead05be0d7478c402b80be00142b181d502f900a602f8027000a0754012856302fa005c00d82c10fe2012c01d402780be005c00281d5004a060c00d801f0ac648f401482ab00060e340be9041022a506c01787f330b60c2c0718ead09ea07dc2d182030495001600b8025000a266a012c0170306005c2b1800302e2503ccd8805923bd008602f81b4801b006c37c95eb225601cc9998738800b005c0108005001a00c402a80610a02006c00f8563004a04d400080370b7e1124020803d090e01ec015804d03065c7cce280d10e7204ecc8280b1004d013602f808b0e7200640ab96268057005c00680010ac600f4243803100aa00840128135006e112c00f8207040a64b401591e1171e4f14c718182807b00c43a6800500c500de02f8563031218e2012c017000a003401885630351008600b8005001a00c42808563007a06a2002c501006201548b985630009003601885012d6200247e8805f00621404481800d007a020a006c05f002e000c280803112065ac4b61804d008200340c18171006e0a3490e80550ac6090c667898d004a092a006c05f0012003400d811d0042020c07d815d0ab21c440ad404d8ac6112437482088063140402680712f4e00c495e861480e3013403891730cf60b4a002c0050006155c01e404d813e401400f8501009a4874106404d8ac6013204fc563061502662b199f0812f158c2ce4095899213c2049c56304a5023e2b183008033006c00c40898582162a043c18116c50216375801e8103178c0ce4021804210ca03fc60d003d01f61cf801e80ef158cc344075804610a2039c5630ea901ae0ea902880d3007c36040618d52007a02ac69d003d0106a71801e806f1bf4af7801e8053017c009906f003e064c354816707120cac044803d07820002010c4cb00be158c30884ed0f22147c32686e7003e538c25d829d0eba45b4044401da102038a00dc05f052a017c2b1801b0042007430b804100060184419914907d1008e02f801b0046) (ReplayFast.packedGroup 4 0xb200fc01f141900be08e802793d2008601380b30022008401a800f000100b600484af0b4e0a8c79e402782ca013a007c0090056003c01384af0c0900ae3fc8009805600240b282ca8057280c000803900223da41a8818d22e22812007c223030211d40098027001d008650380210021006621580188053017c3474005800a19aa013c00504510096002847c80475264023402181ea011a00fcd47008d007602f85c0802f12dc023401380be05f2008c005140100260028a01009e00240118a1e8013011c00480f5140d002602f8017000a011c011836b0b3e414c33c8009096e39ec00882ad01921c341268d028023001411181810aa2003e00980108013001402f859f20a619e41c1835b043a000423a80092c161ccc91a91070b8251e409383a506b6167c1c182d9229609fa004c05f008e167c82986792f360024846850b22d248accd88223001d002600280172f3608741ad859f207e611416c876d2a56002403a401b802e001427980d90139006600b98ce8027003c820806722d617ca008c05b0b55003e02f861900050036002816c8013015c0014005802e0014021801f0ac60024006807f05a60a4c00780c700220e2c0b880850026035c02b83c3029e00b406485b931160052009c005002200240b8804305a6165c0284011802e))) (q (ReplayFast.packedGroup 3 0x9c009801f001a033433c8005000e0a7400884a7012a01241a5400d804e00ac004801f00170e3c0028007053a004c50280170fc2002c4f58015041e00340ec871114f23a6200ac02700261f843f38005000e035c1ab829d08ea14940a682df05d600a400e8449002a02a200bca05000a001c14e8016803f281c01780790021005e017800913ea27ec1b489f28027009c0048013000a001c06b89fd0f7a48f450340138022005c79a4005800a0004003c47500250016018802b004200440128005000e00d49ff805d003d00d60158007000a0044257861e800f00ac0348007000a00442578081027e281a018c0110ae6) (q (ReplayFast.packedGroup 2 0x3c00185a7140e001c00c800b0afe16144fe801b03762a6a005c02b000a0604001800700320044111802d008a0412003c027000a06040018171044600cc2398022800b009c0158009001a002c015800d000a001c06b89fd053a0c0c503400da2e2005401780270056004c00f800d063e1f8498040158056) (ReplayFast.packedGroup 0 0x20024015802f000a060425282230022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37985 : (runProg 6 (evenMask 217) (s37985,get4 s37985 0) p37985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h39 h64 h76 h78 h80 h88 h103 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4049 u12 12) u14 14) u76 76) u78 78)
  have u81 := (R (R (R (R Z4050 u12 12) u14 14) u76 76) u78 78)
  have u33 := (R (R (R (R Z4051 u12 12) u14 14) u76 76) u78 78)
  have u97 := (R (R (R (R Z4052 u12 12) u14 14) u76 76) u78 78)
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s37985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3060,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,(R (R (R (R Z4917 u12 12) u14 14) u76 76) u78 78),Z1029,Z1029⟩,⟨Z1830,Z5702,Z1830,Z1830⟩,⟨(R Z2456 u64 64),Z7552,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z167 u12 12),Z3384,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1307,(R (R Z4989 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1970,Z6830,Z1970,Z1970⟩,⟨(R u113 Z2616 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,Z3683,Z366,Z366⟩,⟨Z1418,(R (R Z5096 u14 14) u78 78),Z1418,Z1418⟩,⟨Z2136,(R (R Z7026 u64 64) u128 128),Z2136,Z2136⟩,⟨Z2778,(R (R Z7775 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z823 80),Z3884,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1582 93),Z5296,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2253,Z7267,Z2253,Z2253⟩,Z2965⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3088,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5870,Z1852,Z1852⟩,⟨(R u113 Z2506 113),Z7589,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3488,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,(R (R Z5008 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u39 Z2001 39),Z6851,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2663,Z7690,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z441 65),Z3735,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,(R (R Z5144 u14 14) u78 78),Z1452,Z1452⟩,⟨Z2177,(R (R Z7115 u24 24) u88 88),Z2177,Z2177⟩,⟨(R u39 Z2807 39),(R (R Z7802 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z923,(R (R Z4747 u12 12) u76 76),Z923,Z923⟩,⟨(R u80 Z1638 80),Z5378,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2290 u76 76),(R (R Z7340 u24 24) u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z2988⟩⟩,⟨⟨⟨Z88,(R (R Z3206 u125 125) u128 128),Z88,Z88⟩,⟨(R Z1144 u88 88),(R (R Z4952 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1869,(R (R Z6763 u64 64) u128 128),Z1869,Z1869⟩,⟨(R u49 Z2531 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z3543,Z289,Z289⟩,⟨Z1370,(R (R Z5028 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2046,(R (R Z6873 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2679,(R (R Z7726 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z512,Z3799,Z512,Z512⟩,⟨(R u93 Z1486 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2205,(R (R Z7144 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2846,(R (R Z7829 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z962 u17 17),Z4783,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1755,Z5455,Z1755,Z1755⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7376 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3009⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,(R (R Z4969 u12 12) u76 76),Z1194,Z1194⟩,⟨Z1948,Z6807,Z1948,Z1948⟩,⟨(R u49 Z2578 49),(R (R Z7653 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z329,Z3616,Z329,Z329⟩,⟨Z1400,(R (R Z5056 u12 12) u76 76),Z1400,Z1400⟩,⟨(R Z2078 u103 103),(R (R Z6971 u24 24) u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2751,Z7748,Z2751,Z2751⟩⟩,⟨⟨(R Z562 u76 76),Z3860,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1533 93),Z5231,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2232,(R (R Z7227 u24 24) u88 88),Z2232,Z2232⟩,Z2893⟩,⟨⟨Z991,Z4887,Z991,Z991⟩,⟨(R (R Z1813 u97 97) u103 103),Z5581,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u45 Z2385 45),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3067,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),(R (R Z4921 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,Z5721,Z1834,Z1834⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7565 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3399,Z179,Z179⟩,⟨Z1327,(R (R Z4993 u12 12) u76 76),Z1327,Z1327⟩,⟨Z1974,(R (R Z6838 u64 64) u128 128),Z1974,Z1974⟩,⟨Z2634,(R (R Z7673 u24 24) u88 88),Z2634,Z2634⟩⟩,⟨⟨(R u80 Z381 80),Z3696,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1426,(R (R Z5101 u14 14) u78 78),Z1426,Z1426⟩,⟨Z2156,(R (R Z7056 u24 24) u88 88),Z2156,Z2156⟩,⟨Z2782,(R (R Z7781 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z4734 u12 12) u76 76),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u93 Z1592 93),Z5309,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2265 u12 12),(R (R Z7282 u64 64) u128 128),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z2972⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3098,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),(R (R Z4939 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,(R (R Z6730 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u113 Z2512 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3495,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,(R (R Z5012 u12 12) u76 76),Z1351,Z1351⟩,⟨(R u39 Z2033 39),Z6856,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2667,Z7701,Z2667,Z2667⟩⟩,⟨⟨(R Z455 u77 77),Z3759,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1462 u76 76),(R (R Z5153 u14 14) u78 78),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2183,Z7120,Z2183,Z2183⟩,⟨Z2820,(R (R Z7807 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z928,(R (R Z4751 u14 14) u78 78),Z928,Z928⟩,⟨Z1723,Z5404,Z1723,Z1723⟩,⟨(R Z2294 u76 76),Z7346,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3211,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z4956 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z6773,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2551 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3575,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1382,(R (R Z5040 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2056,(R (R Z6880 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u113 Z2713 113),Z7733,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3827,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5188 u14 14) u78 78),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2212,Z7150,Z2212,Z2212⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7836 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z970,Z4825,Z970,Z970⟩,⟨(R Z1760 u97 97),Z5490,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u45 Z2335 45),(R (R Z7489 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3023⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),(R (R Z4975 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1956,(R (R Z6817 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u49 Z2588 49),(R (R Z7657 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z3620,Z340,Z340⟩,⟨Z1404,(R (R Z5069 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2082,(R (R Z6975 u24 24) u88 88),Z2082,Z2082⟩,⟨Z2763,Z7754,Z2763,Z2763⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z3868,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5240,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2237,(R (R Z7233 u24 24) u88 88),Z2237,Z2237⟩,(R u113 Z2928 113)⟩,⟨⟨Z998,(R (R (R (R Z4904 u12 12) u14 14) u76 76) u78 78),Z998,Z998⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R u45 Z2395 45),Z7519,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3074 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u88 88),(R (R Z4925 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1838,Z5800,Z1838,Z1838⟩,⟨(R u80 Z2474 80),(R (R Z7570 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R Z188 u76 76),Z3424,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1336,(R (R Z4999 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u39 Z1984 39),Z6842,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2649,(R (R Z7678 u24 24) u88 88),Z2649,Z2649⟩⟩,⟨⟨Z392,Z3719,Z392,Z392⟩,⟨(R Z1439 u12 12),(R (R Z5131 u14 14) u78 78),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2165,(R (R Z7107 u24 24) u88 88),Z2165,Z2165⟩,⟨Z2786,(R (R Z7786 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z901,(R (R Z4738 u12 12) u76 76),Z901,Z901⟩,⟨Z1604,Z5321,Z1604,Z1604⟩,⟨Z2271,(R (R Z7319 u64 64) u128 128),Z2271,Z2271⟩,Z2978⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3102,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R (R Z4943 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1860,Z6740,Z1860,Z1860⟩,⟨(R u49 Z2523 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z259,Z3503,Z259,Z259⟩,⟨Z1356,(R (R Z5018 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u39 Z2037 39),Z6861,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2671,Z7710,Z2671,Z2671⟩⟩,⟨⟨(R Z483 u12 12),Z3763,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2187,Z7129,Z2187,Z2187⟩,⟨(R Z2834 u103 103),(R (R Z7814 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4761 u14 14) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1734 u33 33),Z5414,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u45 Z2306 45),Z7354,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2996⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3237 u61 61),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1171 u24 24),(R (R Z4961 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1927,(R (R Z6794 u24 24) u88 88),Z1927,Z1927⟩,⟨(R u113 Z2555 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z302,Z3589,Z302,Z302⟩,⟨Z1388,(R (R Z5045 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2070,(R (R Z6900 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u113 Z2726 113),Z7739,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z554,Z3843,Z554,Z554⟩,⟨(R u29 Z1504 29),(R (R Z5192 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2220,(R (R Z7157 u64 64) u128 128),Z2220,Z2220⟩,⟨Z2872,(R (R Z7841 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z981,Z4842,Z981,Z981⟩,⟨Z1765,Z5518,Z1765,Z1765⟩,⟨(R u109 Z2358 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3029⟩⟩,⟨⟨⟨Z148,Z3339,Z148,Z148⟩,⟨(R u29 Z1255 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,(R (R Z6821 u24 24) u88 88),Z1962,Z1962⟩,⟨(R u113 Z2602 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3637,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1409,(R (R Z5083 u14 14) u78 78),Z1409,Z1409⟩,⟨(R Z2107 u33 33),(R (R Z6991 u64 64) u128 128),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2770,(R (R Z7762 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z755 80),Z3876,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1564 29),Z5247,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2241,Z7243,Z2241,Z2241⟩,(R Z2942 u125 125)⟩,⟨⟨Z1005,(R (R (R (R Z4908 u12 12) u14 14) u76 76) u78 78),Z1005,Z1005⟩,⟨Z1822,Z5618,Z1822,Z1822⟩,⟨(R u109 Z2409 109),Z7525,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3080,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5857,Z1848,Z1848⟩,⟨(R u49 Z2490 49),(R (R Z7574 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3463,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1343,(R (R Z5003 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u39 Z1993 39),(R (R Z6847 u64 64) u128 128),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2659,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z406,Z3726,Z406,Z406⟩,⟨Z1444,(R (R Z5137 u14 14) u78 78),Z1444,Z1444⟩,⟨Z2173,(R (R Z7111 u24 24) u88 88),Z2173,Z2173⟩,⟨Z2796,(R (R Z7796 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4742 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5350,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2279,(R (R Z7334 u24 24) u88 88),Z2279,Z2279⟩,Z2984⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3181 u61 61) u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z4948 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1865,(R (R Z6747 u64 64) u128 128),Z1865,Z1865⟩,⟨(R u49 Z2527 49),(R (R Z7633 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,Z3531,Z277,Z277⟩,⟨Z1360,(R (R Z5023 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2041,(R (R Z6868 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2675,Z7716,Z2675,Z2675⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3773,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1477 29),(R (R Z5175 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2197,Z7137,Z2197,Z2197⟩,⟨(R Z2839 u103 103),Z7820,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z941,(R (R Z4767 u14 14) u78 78),Z941,Z941⟩,⟨Z1749,Z5434,Z1749,Z1749⟩,⟨(R u109 Z2315 109),Z7364,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3000⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3259 u125 125) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R (R Z4965 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1940,Z6801,Z1940,Z1940⟩,⟨Z2574,(R (R Z7649 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u39 Z315 39),Z3596,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1393,(R (R Z5052 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2074,(R (R Z6947 u24 24) u88 88),Z2074,Z2074⟩,⟨Z2747,Z7743,Z2747,Z2747⟩⟩,⟨⟨Z558,Z3852,Z558,Z558⟩,⟨(R u93 Z1527 93),Z5204,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2225,(R (R Z7172 u64 64) u128 128),Z2225,Z2225⟩,⟨(R Z2889 u88 88),(R (R Z7848 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z985 u81 81),Z4859,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1800,Z5569,Z1800,Z1800⟩,⟨(R Z2381 u78 78),(R (R Z7506 u24 24) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3033⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3353,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1292 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1966,(R (R Z6825 u24 24) u88 88),Z1966,Z1966⟩,⟨(R u113 Z2612 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z3645,Z353,Z353⟩,⟨Z1413,(R (R Z5087 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u109 Z2121 109),Z7009,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2774,Z7770,Z2774,Z2774⟩⟩,⟨⟨(R Z776 u77 77),Z3880,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1568 29),Z5256,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2245,Z7257,Z2245,Z2245⟩,Z2958⟩,⟨⟨Z1019,(R (R (R (R Z4912 u12 12) u14 14) u76 76) u78 78),Z1019,Z1019⟩,⟨Z1826,Z5693,Z1826,Z1826⟩,⟨(R u109 Z2421 109),(R (R Z7538 u64 64) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3061,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1030,(R (R (R (R Z4918 u12 12) u14 14) u76 76) u78 78),Z1030,Z1030⟩,⟨Z1831,Z5704,Z1831,Z1831⟩,⟨(R Z2457 u16 16),(R (R Z7556 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z173,Z3385,Z173,Z173⟩,⟨Z1321,(R (R Z4990 u12 12) u76 76),Z1321,Z1321⟩,⟨Z1971,Z6831,Z1971,Z1971⟩,⟨(R u113 Z2617 113),(R (R Z7670 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3684,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1420,(R (R Z5098 u14 14) u78 78),Z1420,Z1420⟩,⟨Z2150,(R (R Z7030 u64 64) u128 128),Z2150,Z2150⟩,⟨Z2779,Z7776,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z3885,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1583 93),Z5302,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2254,(R (R Z7271 u64 64) u128 128),Z2254,Z2254⟩,Z2968⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3092,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1091 u81 81),(R (R Z4936 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1853,Z5871,Z1853,Z1853⟩,⟨(R u113 Z2507 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3489,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,(R (R Z5009 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u39 Z2002 39),Z6853,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2664,(R (R Z7696 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1454,(R (R Z5145 u14 14) u78 78),Z1454,Z1454⟩,⟨Z2179,(R (R Z7116 u24 24) u88 88),Z2179,Z2179⟩,⟨Z2815,Z7803,Z2815,Z2815⟩⟩,⟨⟨Z924,(R (R Z4748 u12 12) u76 76),Z924,Z924⟩,⟨(R u80 Z1644 80),Z5399,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2291 u76 76),(R (R Z7341 u24 24) u88 88),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3207 u125 125) u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),(R (R Z4953 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1870,(R (R Z6767 u24 24) u88 88),Z1870,Z1870⟩,⟨(R u49 Z2532 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3564,Z292,Z292⟩,⟨Z1376,(R (R Z5036 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2047,Z6874,Z2047,Z2047⟩,⟨Z2680,Z7730,Z2680,Z2680⟩⟩,⟨⟨Z531,Z3813,Z531,Z531⟩,⟨(R u93 Z1489 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2209,Z7146,Z2209,Z2209⟩,⟨Z2852,Z7830,Z2852,Z2852⟩⟩,⟨⟨Z967,Z4811,Z967,Z967⟩,⟨Z1756,Z5457,Z1756,Z1756⟩,⟨(R u45 Z2330 45),Z7378,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3011⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3319,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R (R Z4970 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1951,Z6810,Z1951,Z1951⟩,⟨(R u49 Z2579 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,Z3617,Z331,Z331⟩,⟨Z1401,(R (R Z5058 u14 14) u78 78),Z1401,Z1401⟩,⟨(R Z2079 u103 103),(R (R Z6972 u24 24) u88 88),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2754,Z7749,Z2754,Z2754⟩⟩,⟨⟨(R Z563 u76 76),Z3861,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1535 93),Z5232,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2233,(R (R Z7229 u24 24) u88 88),Z2233,Z2233⟩,(R u49 Z2895 49)⟩,⟨⟨Z992,Z4901,Z992,Z992⟩,⟨(R (R Z1814 u97 97) u103 103),Z5584,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u45 Z2386 45),Z7512,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3068,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1037 u88 88),(R (R Z4922 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1835,Z5757,Z1835,Z1835⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7567 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z180,Z3413,Z180,Z180⟩,⟨Z1329,(R (R Z4995 u12 12) u76 76),Z1329,Z1329⟩,⟨Z1975,Z6839,Z1975,Z1975⟩,⟨Z2645,(R (R Z7674 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u80 Z384 80),Z3704,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1428,(R (R Z5109 u14 14) u78 78),Z1428,Z1428⟩,⟨Z2157,(R (R Z7083 u24 24) u88 88),Z2157,Z2157⟩,⟨Z2783,Z7782,Z2783,Z2783⟩⟩,⟨⟨Z883,(R (R Z4735 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1593 93),Z5310,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2268 u12 12),Z7284,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z2973⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3099 u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1118 u24 24),(R (R Z4940 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1857,(R (R Z6736 u24 24) u88 88),Z1857,Z1857⟩,⟨(R u113 Z2515 113),Z7613,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3498,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,(R (R Z5014 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u39 Z2034 39),Z6857,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2668,Z7703,Z2668,Z2668⟩⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,⟨(R Z1463 u76 76),(R (R Z5154 u14 14) u78 78),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2184,Z7124,Z2184,Z2184⟩,⟨Z2822,Z7808,Z2822,Z2822⟩⟩,⟨⟨Z929,(R (R Z4753 u14 14) u78 78),Z929,Z929⟩,⟨Z1727,Z5407,Z1727,Z1727⟩,⟨(R u45 Z2297 45),Z7350,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2993⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3232 u61 61) u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R (R Z4957 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z6774,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3577,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1383,(R (R Z5041 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2067,(R (R Z6882 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u113 Z2714 113),Z7734,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z537 u12 12),Z3829,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1500,(R (R Z5189 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2217,(R (R Z7151 u64 64) u128 128),Z2217,Z2217⟩,⟨(R (R Z2866 u24 24) u64 64),Z7838,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z971,Z4831,Z971,Z971⟩,⟨(R Z1761 u97 97),Z5503,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u45 Z2337 45),Z7490,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3024⟩⟩,⟨⟨⟨Z139,Z3331,Z139,Z139⟩,⟨(R Z1199 u88 88),(R (R Z4976 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1957,(R (R Z6818 u24 24) u88 88),Z1957,Z1957⟩,⟨(R u49 Z2589 49),(R (R Z7658 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,Z3632,Z343,Z343⟩,⟨Z1406,(R (R Z5071 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2083,(R (R Z6979 u24 24) u88 88),Z2083,Z2083⟩,⟨Z2764,Z7756,Z2764,Z2764⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3873,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5241,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2238,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z2238,Z2238⟩,(R u113 Z2933 113)⟩,⟨⟨Z999,(R (R (R (R Z4905 u12 12) u14 14) u76 76) u78 78),Z999,Z999⟩,⟨Z1819,Z5599,Z1819,Z1819⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7521 u64 64) u128 128),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3075 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),(R (R Z4926 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1845,Z5849,Z1845,Z1845⟩,⟨(R u80 Z2476 80),(R (R Z7571 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R Z189 u76 76),Z3427,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1337,(R (R Z5000 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u39 Z1987 39),Z6843,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2650,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u80 Z394 80),Z3722,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1440,(R (R Z5132 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2166,(R (R Z7108 u24 24) u88 88),Z2166,Z2166⟩,⟨Z2787,(R (R Z7790 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z904 u17 17),(R (R Z4739 u12 12) u76 76),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1606,Z5326,Z1606,Z1606⟩,⟨Z2273,(R (R Z7331 u64 64) u128 128),Z2273,Z2273⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3103 u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z4945 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1861,Z6743,Z1861,Z1861⟩,⟨(R u49 Z2524 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z263,Z3505,Z263,Z263⟩,⟨Z1357,(R (R Z5019 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u39 Z2038 39),(R (R Z6862 u64 64) u128 128),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2672,(R (R Z7711 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z495,Z3764,Z495,Z495⟩,⟨(R u29 Z1470 29),(R (R Z5162 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2188,Z7131,Z2188,Z2188⟩,⟨(R Z2836 u103 103),(R (R Z7816 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4764 u14 14) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1735 u33 33),Z5415,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7356,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z2997⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3254,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1172 u24 24),(R (R Z4962 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1930,Z6795,Z1930,Z1930⟩,⟨(R u113 Z2556 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z3591,Z308,Z308⟩,⟨Z1390,(R (R Z5046 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2071,(R (R Z6905 u24 24) u88 88),Z2071,Z2071⟩,⟨(R Z2731 u125 125),(R (R Z7740 u64 64) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z555,Z3845,Z555,Z555⟩,⟨(R u29 Z1505 29),Z5195,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2222,(R (R Z7162 u64 64) u128 128),Z2222,Z2222⟩,⟨Z2878,(R (R Z7842 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z982,Z4846,Z982,Z982⟩,⟨(R u39 Z1770 39),Z5547,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 Z2360 109),(R (R Z7501 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3030⟩⟩,⟨⟨⟨Z154,Z3341,Z154,Z154⟩,⟨(R u93 Z1281 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,(R (R Z6822 u24 24) u88 88),Z1963,Z1963⟩,⟨(R u113 Z2603 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3639,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1410,(R (R Z5084 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u109 Z2110 109),Z6994,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2771,(R (R Z7767 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u80 Z756 80),Z3877,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1565 29),Z5252,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2242,Z7248,Z2242,Z2242⟩,Z2946⟩,⟨⟨Z1009,(R (R (R (R Z4909 u12 12) u14 14) u76 76) u78 78),Z1009,Z1009⟩,⟨Z1823,Z5620,Z1823,Z1823⟩,⟨(R u109 Z2411 109),Z7526,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3082,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,Z5859,Z1849,Z1849⟩,⟨(R u49 Z2492 49),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3464,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1344,(R (R Z5005 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u39 Z1996 39),Z6848,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2660,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z408 1),Z3729,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1446,(R (R Z5139 u14 14) u78 78),Z1446,Z1446⟩,⟨Z2174,(R (R Z7112 u24 24) u88 88),Z2174,Z2174⟩,⟨(R u39 Z2797 39),Z7797,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z920,(R (R Z4744 u12 12) u76 76),Z920,Z920⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5359,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2280,(R (R Z7335 u24 24) u88 88),Z2280,Z2280⟩,Z2985⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3182 u61 61) u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,(R (R Z4949 u12 12) u76 76),Z1141,Z1141⟩,⟨Z1866,(R (R Z6752 u24 24) u88 88),Z1866,Z1866⟩,⟨(R u49 Z2528 49),(R (R Z7634 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,Z3536,Z283,Z283⟩,⟨Z1362,(R (R Z5025 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2042,Z6869,Z2042,Z2042⟩,⟨Z2676,(R (R Z7717 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3774,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5176 u14 14) u78 78),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2198,Z7138,Z2198,Z2198⟩,⟨Z2840,Z7821,Z2840,Z2840⟩⟩,⟨⟨(R Z957 u17 17),Z4772,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1750,Z5436,Z1750,Z1750⟩,⟨(R u109 Z2318 109),(R (R Z7369 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3004⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3260 u125 125) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,(R (R Z4966 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1943,Z6803,Z1943,Z1943⟩,⟨Z2575,(R (R Z7650 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u39 Z320 39),Z3613,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1394,(R (R Z5053 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2075,(R (R Z6958 u64 64) u128 128),Z2075,Z2075⟩,⟨Z2748,Z7745,Z2748,Z2748⟩⟩,⟨⟨(R Z559 u76 76),Z3854,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1528 93),Z5205,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2229,(R (R Z7176 u24 24) u88 88),Z2229,Z2229⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7850 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z986 u81 81),Z4864,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1801,Z5577,Z1801,Z1801⟩,⟨Z2382,(R (R Z7507 u24 24) u88 88),Z2382,Z2382⟩,Z3034⟩⟩,⟨⟨⟨Z164,Z3357,Z164,Z164⟩,⟨(R u93 Z1293 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,(R (R Z6826 u24 24) u88 88),Z1967,Z1967⟩,⟨(R u113 Z2613 113),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z3647,Z354,Z354⟩,⟨Z1414,(R (R Z5090 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u109 Z2122 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2775,Z7771,Z2775,Z2775⟩⟩,⟨⟨(R u80 Z811 80),Z3881,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1569 29),Z5257,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2247,Z7259,Z2247,Z2247⟩,Z2959⟩,⟨⟨Z1023,(R (R (R (R Z4914 u12 12) u14 14) u76 76) u78 78),Z1023,Z1023⟩,⟨Z1827,Z5694,Z1827,Z1827⟩,⟨(R u109 Z2424 109),(R (R Z7545 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3062,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1031,(R (R (R (R Z4919 u12 12) u14 14) u76 76) u78 78),Z1031,Z1031⟩,⟨Z1832,Z5705,Z1832,Z1832⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7560 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z174,Z3392,Z174,Z174⟩,⟨Z1322,(R (R Z4991 u12 12) u76 76),Z1322,Z1322⟩,⟨Z1972,Z6833,Z1972,Z1972⟩,⟨Z2626,(R (R Z7671 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3688,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1422,(R (R Z5099 u14 14) u78 78),Z1422,Z1422⟩,⟨Z2151,(R (R Z7036 u64 64) u128 128),Z2151,Z2151⟩,⟨Z2780,Z7778,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z3886,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u93 Z1590 93),Z5304,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2256,Z7273,Z2256,Z2256⟩,Z2969⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3093,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R (R Z4937 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1854,(R (R Z6719 u24 24) u88 88),Z1854,Z1854⟩,⟨(R u113 Z2508 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3491,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,(R (R Z5010 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2030,Z6854,Z2030,Z2030⟩,⟨Z2665,Z7697,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z447 65),Z3756,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1457,(R (R Z5146 u14 14) u78 78),Z1457,Z1457⟩,⟨Z2180,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z2180,Z2180⟩,⟨Z2817,Z7805,Z2817,Z2817⟩⟩,⟨⟨Z926,(R (R Z4749 u12 12) u76 76),Z926,Z926⟩,⟨(R (R Z1654 u88 88) u128 128),Z5400,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2292 u76 76),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z2990⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3208 u125 125) u128 128),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,(R (R Z4954 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1871,Z6769,Z1871,Z1871⟩,⟨(R u113 Z2549 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3566,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1380,(R (R Z5038 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2048,Z6875,Z2048,Z2048⟩,⟨(R u49 Z2682 49),(R (R Z7731 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z534 u12 12),Z3823,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z5184 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2210,Z7147,Z2210,Z2210⟩,⟨(R Z2861 u64 64),(R (R Z7831 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z968,Z4822,Z968,Z968⟩,⟨Z1757,Z5459,Z1757,Z1757⟩,⟨(R u45 Z2331 45),(R (R Z7382 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3320,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R (R Z4972 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1953,Z6812,Z1953,Z1953⟩,⟨(R u49 Z2586 49),(R (R Z7655 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z332,Z3618,Z332,Z332⟩,⟨Z1402,(R (R Z5066 u14 14) u78 78),Z1402,Z1402⟩,⟨(R Z2080 u103 103),(R (R Z6973 u24 24) u88 88),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2757,Z7751,Z2757,Z2757⟩⟩,⟨⟨Z724,Z3863,Z724,Z724⟩,⟨(R Z1552 u78 78),Z5234,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2235,(R (R Z7230 u24 24) u88 88),Z2235,Z2235⟩,(R u113 Z2921 113)⟩,⟨⟨Z993,Z4902,Z993,Z993⟩,⟨(R Z1815 u97 97),Z5585,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7515,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3072,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),(R (R Z4923 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1836,Z5770,Z1836,Z1836⟩,⟨(R u80 Z2468 80),(R (R Z7568 u24 24) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z183,Z3417,Z183,Z183⟩,⟨Z1330,(R (R Z4996 u12 12) u76 76),Z1330,Z1330⟩,⟨Z1976,Z6840,Z1976,Z1976⟩,⟨Z2646,(R (R Z7676 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u80 Z388 80),Z3708,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1431,(R (R Z5121 u14 14) u78 78),Z1431,Z1431⟩,⟨Z2159,(R (R Z7094 u64 64) u128 128),Z2159,Z2159⟩,⟨Z2784,Z7784,Z2784,Z2784⟩⟩,⟨⟨Z894,(R (R Z4736 u12 12) u76 76),Z894,Z894⟩,⟨(R u93 Z1594 93),Z5317,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2269,(R (R Z7289 u64 64) u128 128),Z2269,Z2269⟩,Z2975⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3100 u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1119 u24 24),(R (R Z4941 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1858,Z6738,Z1858,Z1858⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7617 u64 64) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3500,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1354,(R (R Z5015 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u39 Z2035 39),Z6858,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2669,(R (R Z7704 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨Z469,Z3761,Z469,Z469⟩,⟨(R Z1464 u76 76),(R (R Z5156 u14 14) u78 78),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2185,(R (R Z7127 u64 64) u128 128),Z2185,Z2185⟩,⟨Z2828,Z7809,Z2828,Z2828⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z4757 u14 14) u78 78),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1729,Z5408,Z1729,Z1729⟩,⟨(R u45 Z2298 45),Z7351,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2994⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3234 u61 61) u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1169 u24 24),(R (R Z4959 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6778 u64 64) u128 128),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3581,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1384,(R (R Z5043 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2068,(R (R Z6883 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u113 Z2719 113),Z7735,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z550,Z3830,Z550,Z550⟩,⟨(R u29 Z1501 29),(R (R Z5190 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2218,Z7153,Z2218,Z2218⟩,⟨Z2867,(R (R Z7839 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z979,Z4835,Z979,Z979⟩,⟨(R Z1762 u97 97),Z5504,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u109 Z2356 109),Z7495,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3026⟩⟩,⟨⟨⟨Z141,Z3333,Z141,Z141⟩,⟨Z1200,(R (R Z4977 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1960,(R (R Z6819 u24 24) u88 88),Z1960,Z1960⟩,⟨(R u49 Z2590 49),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z347,Z3633,Z347,Z347⟩,⟨Z1407,(R (R Z5073 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u45 Z2084 45),(R (R Z6980 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2768,Z7757,Z2768,Z2768⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3874,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z5244,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2239,Z7238,Z2239,Z2239⟩,(R u113 Z2934 113)⟩,⟨⟨Z1003,(R (R (R (R Z4906 u12 12) u14 14) u76 76) u78 78),Z1003,Z1003⟩,⟨Z1820,Z5602,Z1820,Z1820⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7522,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3046⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z3077 u64 64),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1042,(R (R Z4927 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1846,Z5854,Z1846,Z1846⟩,⟨(R u80 Z2479 80),(R (R Z7572 u24 24) u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z190,Z3460,Z190,Z190⟩,⟨Z1341,(R (R Z5001 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u39 Z1989 39),Z6845,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2651,(R (R Z7683 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u80 Z397 80),Z3724,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1441,(R (R Z5135 u14 14) u78 78),Z1441,Z1441⟩,⟨Z2170,(R (R Z7109 u24 24) u88 88),Z2170,Z2170⟩,⟨Z2789,(R (R Z7793 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z4740 u12 12) u76 76),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5345,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2274,(R (R Z7332 u24 24) u88 88),Z2274,Z2274⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3104 u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R (R Z4946 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1862,Z6744,Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R (R Z7631 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z266,Z3506,Z266,Z266⟩,⟨Z1358,(R (R Z5020 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u39 Z2039 39),Z6863,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2673,Z7712,Z2673,Z2673⟩⟩,⟨⟨Z505,Z3765,Z505,Z505⟩,⟨(R u29 Z1473 29),(R (R Z5163 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2189,Z7133,Z2189,Z2189⟩,⟨(R Z2837 u103 103),(R (R Z7817 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4765 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1736 u33 33),Z5417,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u109 Z2313 109),(R (R Z7361 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2998⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3255,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1173 u24 24),(R (R Z4963 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,Z6799,Z1936,Z1936⟩,⟨(R u113 Z2557 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3594,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1391,(R (R Z5047 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2072,(R (R Z6920 u24 24) u88 88),Z2072,Z2072⟩,⟨Z2734,Z7741,Z2734,Z2734⟩⟩,⟨⟨Z556,Z3847,Z556,Z556⟩,⟨(R u29 Z1507 29),Z5196,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2223,(R (R Z7169 u64 64) u128 128),Z2223,Z2223⟩,⟨(R Z2887 u128 128),(R (R Z7845 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z983 u81 81),Z4847,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1789 u33 33),Z5550,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u109 Z2361 109),(R (R Z7503 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3031⟩⟩,⟨⟨⟨Z160,Z3351,Z160,Z160⟩,⟨(R u93 Z1286 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1964,(R (R Z6823 u24 24) u88 88),Z1964,Z1964⟩,⟨(R u113 Z2604 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3642,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1411,(R (R Z5085 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u109 Z2115 109),(R (R Z7000 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2772,(R (R Z7768 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u80 Z757 80),Z3878,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1566 29),Z5254,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2243,Z7249,Z2243,Z2243⟩,Z2950⟩,⟨⟨Z1017,(R (R (R (R Z4910 u12 12) u14 14) u76 76) u78 78),Z1017,Z1017⟩,⟨Z1824,Z5641,Z1824,Z1824⟩,⟨(R u109 Z2412 109),(R (R Z7530 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3086,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z5865,Z1850,Z1850⟩,⟨(R u49 Z2496 49),Z7582,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z194,Z3465,Z194,Z194⟩,⟨Z1345,(R (R Z5006 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u39 Z1998 39),Z6849,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2661,Z7688,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z421 1),Z3732,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1448,(R (R Z5141 u14 14) u78 78),Z1448,Z1448⟩,⟨Z2175,(R (R Z7113 u24 24) u88 88),Z2175,Z2175⟩,⟨(R u39 Z2801 39),Z7798,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z921,(R (R Z4745 u12 12) u76 76),Z921,Z921⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5363,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2282,(R (R Z7336 u24 24) u88 88),Z2282,Z2282⟩,Z2986⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3183 u61 61),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),(R (R Z4950 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1867,Z6753,Z1867,Z1867⟩,⟨(R u49 Z2529 49),(R (R Z7635 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3540,Z285,Z285⟩,⟨Z1368,(R (R Z5026 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2044,Z6871,Z2044,Z2044⟩,⟨Z2677,Z7720,Z2677,Z2677⟩⟩,⟨⟨(R Z509 u76 76),Z3793,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5177 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2199,Z7139,Z2199,Z2199⟩,⟨Z2841,(R (R Z7822 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z959 u17 17),Z4781,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1751,Z5437,Z1751,Z1751⟩,⟨(R u109 Z2319 109),Z7371,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3005⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3261 u125 125) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1191,(R (R Z4967 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1945,(R (R Z6805 u64 64) u128 128),Z1945,Z1945⟩,⟨(R u49 Z2576 49),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z321,Z3614,Z321,Z321⟩,⟨Z1395,(R (R Z5054 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2076,(R (R Z6959 u24 24) u88 88),Z2076,Z2076⟩,⟨Z2749,Z7746,Z2749,Z2749⟩⟩,⟨⟨(R Z560 u76 76),Z3855,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1530 93),Z5207,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2230,(R (R Z7203 u24 24) u88 88),Z2230,Z2230⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7851 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z988 u81 81),Z4872,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1811,Z5578,Z1811,Z1811⟩,⟨(R u45 Z2383 45),(R (R Z7508 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3035⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3359,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1299 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1968,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z1968,Z1968⟩,⟨(R u113 Z2614 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,Z3672,Z357,Z357⟩,⟨Z1415,(R (R Z5091 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u109 Z2128 109),Z7017,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2776,Z7773,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z812 80),Z3882,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1580 93),Z5265,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2248,(R (R Z7264 u64 64) u128 128),Z2248,Z2248⟩,Z2961⟩,⟨⟨Z1024,(R (R (R (R Z4915 u12 12) u14 14) u76 76) u78 78),Z1024,Z1024⟩,⟨Z1828,Z5699,Z1828,Z1828⟩,⟨Z2435,Z7547,Z2435,Z2435⟩,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3066,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1035,(R (R (R (R Z4920 u12 12) u14 14) u76 76) u78 78),Z1035,Z1035⟩,⟨Z1833,Z5720,Z1833,Z1833⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7563 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3395,Z177,Z177⟩,⟨Z1323,(R (R Z4992 u12 12) u76 76),Z1323,Z1323⟩,⟨Z1973,Z6837,Z1973,Z1973⟩,⟨Z2628,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z380,Z3691,Z380,Z380⟩,⟨Z1424,(R (R Z5100 u14 14) u78 78),Z1424,Z1424⟩,⟨Z2152,(R (R Z7041 u24 24) u88 88),Z2152,Z2152⟩,⟨Z2781,Z7780,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R (R (R Z4733 u12 12) u14 14) u76 76) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1591 93),Z5307,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2259,(R (R Z7277 u64 64) u128 128),Z2259,Z2259⟩,Z2970⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3094,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z4938 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1855,Z6726,Z1855,Z1855⟩,⟨(R u113 Z2511 113),Z7607,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3493,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R (R Z5011 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u39 Z2032 39),(R (R Z6855 u64 64) u128 128),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2666,Z7698,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z452 65),Z3758,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1460 u76 76),(R (R Z5152 u14 14) u78 78),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2182,Z7119,Z2182,Z2182⟩,⟨Z2818,Z7806,Z2818,Z2818⟩⟩,⟨⟨Z927,(R (R Z4750 u12 12) u76 76),Z927,Z927⟩,⟨Z1712,Z5401,Z1712,Z1712⟩,⟨(R Z2293 u76 76),Z7344,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z2991⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3209 u125 125),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R (R Z4955 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6771,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2550 113),(R (R Z7640 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3572,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1381,(R (R Z5039 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2050,(R (R Z6877 u64 64) u128 128),Z2050,Z2050⟩,⟨(R u113 Z2708 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z535 u12 12),Z3826,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z5187 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2211,Z7148,Z2211,Z2211⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7832 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z969,Z4823,Z969,Z969⟩,⟨(R Z1759 u97 97),Z5476,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u45 Z2332 45),(R (R Z7397 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3022⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3325,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),(R (R Z4973 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1954,Z6813,Z1954,Z1954⟩,⟨(R u49 Z2587 49),(R (R Z7656 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z334,Z3619,Z334,Z334⟩,⟨Z1403,(R (R Z5067 u14 14) u78 78),Z1403,Z1403⟩,⟨(R Z2081 u103 103),(R (R Z6974 u24 24) u88 88),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2762,(R (R Z7753 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3866,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1553,Z5235,Z1553,Z1553⟩,⟨Z2236,(R (R Z7231 u24 24) u88 88),Z2236,Z2236⟩,(R u113 Z2927 113)⟩,⟨⟨Z997,Z4903,Z997,Z997⟩,⟨(R (R Z1817 u97 97) u103 103),Z5589,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u45 Z2394 45),Z7516,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3073 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1039,(R (R Z4924 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1837,Z5785,Z1837,Z1837⟩,⟨(R u80 Z2470 80),(R (R Z7569 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z186,Z3422,Z186,Z186⟩,⟨Z1335,(R (R Z4998 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u39 Z1983 39),Z6841,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2647,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u80 Z390 80),Z3716,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1437 u12 12),(R (R Z5127 u14 14) u78 78),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2164,(R (R Z7095 u24 24) u88 88),Z2164,Z2164⟩,⟨Z2785,Z7785,Z2785,Z2785⟩⟩,⟨⟨Z895,(R (R Z4737 u12 12) u76 76),Z895,Z895⟩,⟨(R u93 Z1595 93),Z5320,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2270,Z7311,Z2270,Z2270⟩,Z2976⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3101 u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1121 u24 24),(R (R Z4942 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1859,Z6739,Z1859,Z1859⟩,⟨Z2522,Z7618,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3501,Z247,Z247⟩,⟨Z1355,(R (R Z5017 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u39 Z2036 39),Z6860,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2670,Z7708,Z2670,Z2670⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3762,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R Z1465 u76 76),(R (R Z5158 u14 14) u78 78),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2186,Z7128,Z2186,Z2186⟩,⟨Z2831,(R (R Z7811 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4759 u14 14) u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1730,Z5412,Z1730,Z1730⟩,⟨(R u45 Z2299 45),Z7353,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2995⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3235 u61 61) u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1170 u24 24),(R (R Z4960 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1924,Z6793,Z1924,Z1924⟩,⟨(R u113 Z2554 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3582,Z300,Z300⟩,⟨Z1385,(R (R Z5044 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2069,(R (R Z6889 u24 24) u88 88),Z2069,Z2069⟩,⟨(R u113 Z2720 113),Z7738,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z551,Z3832,Z551,Z551⟩,⟨(R u29 Z1502 29),(R (R Z5191 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2219,Z7154,Z2219,Z2219⟩,⟨Z2869,Z7840,Z2869,Z2869⟩⟩,⟨⟨Z980,Z4836,Z980,Z980⟩,⟨(R Z1763 u97 97),Z5509,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u109 Z2357 109),Z7496,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3028⟩⟩,⟨⟨⟨Z147,Z3335,Z147,Z147⟩,⟨Z1254,(R (R Z4978 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1961,(R (R Z6820 u24 24) u88 88),Z1961,Z1961⟩,⟨(R u49 Z2591 49),(R (R Z7660 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3635,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1408,(R (R Z5081 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u45 Z2090 45),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2769,(R (R Z7758 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z750 u13 13),Z3875,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1557 29),Z5245,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2240,Z7240,Z2240,Z2240⟩,(R u113 Z2939 113)⟩,⟨⟨Z1004,(R (R (R (R Z4907 u12 12) u14 14) u76 76) u78 78),Z1004,Z1004⟩,⟨Z1821,Z5603,Z1821,Z1821⟩,⟨(R u45 Z2398 45),Z7524,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3047⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3078 u64 64),Z35,Z35⟩,⟨(R u29 Z1044 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5856,Z1847,Z1847⟩,⟨(R Z2482 u128 128),(R (R Z7573 u24 24) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z191 u76 76),Z3462,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1342,(R (R Z5002 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u39 Z1990 39),Z6846,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2652,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R Z402 u88 88),Z3725,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1443,(R (R Z5136 u14 14) u78 78),Z1443,Z1443⟩,⟨Z2171,(R (R Z7110 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u39 Z2795 39),(R (R Z7795 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z4741 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5349,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2276,(R (R Z7333 u24 24) u88 88),Z2276,Z2276⟩,Z2983⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3158,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,(R (R Z4947 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1864,Z6746,Z1864,Z1864⟩,⟨(R u49 Z2526 49),(R (R Z7632 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3528,Z276,Z276⟩,⟨Z1359,(R (R Z5022 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u39 Z2040 39),Z6864,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2674,Z7715,Z2674,Z2674⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3767,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1474 29),(R (R Z5174 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2193,(R (R Z7136 u64 64) u128 128),Z2193,Z2193⟩,⟨(R Z2838 u103 103),Z7818,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z936,(R (R Z4766 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1737 u33 33),Z5432,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u109 Z2314 109),Z7362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3258 u125 125) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,(R (R Z4964 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1937,Z6800,Z1937,Z1937⟩,⟨(R u113 Z2558 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3595,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1392,(R (R Z5051 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2073,(R (R Z6931 u64 64) u128 128),Z2073,Z2073⟩,⟨Z2743,Z7742,Z2743,Z2743⟩⟩,⟨⟨Z557,Z3848,Z557,Z557⟩,⟨(R u29 Z1509 29),Z5197,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2224,(R (R Z7171 u64 64) u128 128),Z2224,Z2224⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7847 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z984 u81 81),Z4848,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1799,Z5568,Z1799,Z1799⟩,⟨(R u109 Z2363 109),(R (R Z7505 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3032⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3352,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1287 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1965,(R (R Z6824 u24 24) u88 88),Z1965,Z1965⟩,⟨(R u113 Z2605 113),(R (R Z7664 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3644,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1412,(R (R Z5086 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u109 Z2116 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2773,Z7769,Z2773,Z2773⟩⟩,⟨⟨(R u80 Z758 80),Z3879,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),Z5255,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2244,Z7251,Z2244,Z2244⟩,Z2952⟩,⟨⟨Z1018,(R (R (R (R Z4911 u12 12) u14 14) u76 76) u78 78),Z1018,Z1018⟩,⟨Z1825,Z5660,Z1825,Z1825⟩,⟨(R u109 Z2420 109),Z7533,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3087,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z5867,Z1851,Z1851⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7587 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3467,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1346,(R (R Z5007 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u39 Z1999 39),Z6850,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2662,Z7689,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z434 65),Z3733,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1450,(R (R Z5142 u14 14) u78 78),Z1450,Z1450⟩,⟨Z2176,(R (R Z7114 u24 24) u88 88),Z2176,Z2176⟩,⟨(R u39 Z2804 39),Z7800,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z922,(R (R Z4746 u12 12) u76 76),Z922,Z922⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5367,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2285,(R (R Z7338 u24 24) u88 88),Z2285,Z2285⟩,Z2987⟩⟩,⟨⟨⟨Z87,(R (R Z3205 u125 125) u128 128),Z87,Z87⟩,⟨(R Z1143 u88 88),(R (R Z4951 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1868,Z6759,Z1868,Z1868⟩,⟨(R u49 Z2530 49),(R (R Z7636 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,Z3542,Z286,Z286⟩,⟨Z1369,(R (R Z5027 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2045,Z6872,Z2045,Z2045⟩,⟨Z2678,Z7721,Z2678,Z2678⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3794,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1485 93),(R (R Z5180 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2203,Z7143,Z2203,Z2203⟩,⟨Z2843,(R (R Z7826 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z960 u17 17),Z4782,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1752,Z5438,Z1752,Z1752⟩,⟨(R u109 Z2322 109),Z7372,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3006⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3263 u125 125),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,(R (R Z4968 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1946,(R (R Z6806 u24 24) u88 88),Z1946,Z1946⟩,⟨(R u49 Z2577 49),(R (R Z7652 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z328,Z3615,Z328,Z328⟩,⟨Z1396,(R (R Z5055 u12 12) u76 76),Z1396,Z1396⟩,⟨(R Z2077 u103 103),(R (R Z6970 u64 64) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2750,(R (R Z7747 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R Z561 u76 76),Z3857,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),Z5224,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2231,Z7210,Z2231,Z2231⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7852 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z989,Z4886,Z989,Z989⟩,⟨(R (R Z1812 u97 97) u103 103),Z5580,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7509 u24 24) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3037⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3382,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1304 u81 81),(R (R Z4988 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1969,Z6829,Z1969,Z1969⟩,⟨(R u113 Z2615 113),(R (R Z7668 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,Z3680,Z360,Z360⟩,⟨Z1417,(R (R Z5093 u14 14) u78 78),Z1417,Z1417⟩,⟨(R Z2133 u97 97),(R (R Z7021 u64 64) u128 128),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2777,Z7774,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z813 80),Z3883,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1581 93),Z5295,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2250,Z7266,Z2250,Z2250⟩,Z2962⟩,⟨⟨Z1025,(R (R (R (R Z4916 u12 12) u14 14) u76 76) u78 78),Z1025,Z1025⟩,⟨Z1829,Z5701,Z1829,Z1829⟩,⟨Z2446,(R (R Z7551 u64 64) u128 128),Z2446,Z2446⟩,Z3056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37985 ok37985)
